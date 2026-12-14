module

public import TopComb.KTheory.Clutching.TwistedDegree

@[expose] public section

/-!
# Reduction to linear clutching functions and homotopies

Atiyah–Bott, *On the periodicity theorem for complex vector bundles* (1964), §2–3; Atiyah,
*K-Theory*, §2.2. Let `V` be a line bundle over `X` and `W` injective clutching data over `S(V)`
with target projection `q`. Writing `W = Σ_o v̂_o T_o` with the coefficients `T_none = avg W` and
`T_i = v̄ᵢ (W - avg W)` (which depend only on `W`), and `A = (v̂_o q)_o`, the clutching function
`[[0, A], [-T, 1]]` (`TopComb.KTheory.SMap.lin`) is injective, has degree one less than `W` when
`W` has degree `≥ 2`, and is natural under pullback. For linear `W` it is joined to `W ⊕ 1` by the
linear segment `[[(1 - t) W, t A], [-t T, 1]]`, so that `ν` does not change
(`TopComb.KTheory.SMap.nuLin_lin`).

Two clutching data are *joined* if they are the ends of injective clutching data over
`[0, 1] × X` with constant target projection (`TopComb.KTheory.SMap.Joined`).

* `TopComb.KTheory.SMap.nuLin_eq_of_chain_hdeg`: by reduction, `ν` agrees at the ends of a chain
  of homotopies of bounded degree whose ends are linear;
* `TopComb.KTheory.SMap.joined_vmulOne_thetaExt`: for linear `W`, `v W ⊕ 1` is joined to
  `[[0, v q], [-W, 1 - q]]`, whose `ν` is `ν(W) + [q]`;
* `TopComb.KTheory.SMap.nuLin_eq_of_chain_htame`: hence, multiplying by `v` to remove the
  conjugates `v̄ᵢ`, `ν` agrees at the ends of a chain of homotopies of finite order;
* `TopComb.KTheory.SMap.nuLin_eq_of_joined_true`: **homotopy invariance**: linear clutching data
  joined by any injective homotopy with constant target projection have the same `ν`, since the
  homotopy is uniformly approximated, with the same ends, by one of finite order
  (Stone–Weierstrass).
-/

noncomputable section

namespace TopComb.KTheory

open Matrix
open scoped Kronecker

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {N : ℕ}

namespace Proj

variable {P : Proj X N}

/-- The coefficients of `F = Σ_o v̂_o c_o`: `c_none = avg F` and `c_i = v̄ᵢ (F - avg F)`. -/
def linCoef (P : Proj X N) (F : C(P.sphereBundle, ℂ)) (o : Option (Fin N)) :
    C(P.sphereBundle, ℂ) :=
  o.elim (P.avg F) fun i => star (P.vfun i) * (F - P.avg F)

theorem sum_vhat_mul_linCoef (F : C(P.sphereBundle, ℂ)) (s : P.sphereBundle) :
    ∑ o, P.vhat o s * P.linCoef F o s = F s := by
  rw [Fintype.sum_option]
  simp only [linCoef, vhat, Option.elim_none, Option.elim_some, ContinuousMap.one_apply,
    one_mul, ContinuousMap.mul_apply, ContinuousMap.star_apply, ContinuousMap.sub_apply,
    vfun_apply]
  have h := sphVec_dotProduct s
  simp only [dotProduct, Pi.star_apply] at h
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul, h, one_mul, add_sub_cancel]

theorem linCoef_mem {d : ℕ} {F : C(P.sphereBundle, ℂ)} (hF : F ∈ P.hdeg (d + 1))
    (o : Option (Fin N)) : P.linCoef F o ∈ P.hdeg d := by
  cases o with
  | none => exact avg_mem_hdeg hF d
  | some i => exact star_vfun_mul_sub_avg_mem hF i

/-- The pullback of `P` to `[0, 1] × X`. -/
abbrev cyl (P : Proj X N) : Proj (unitInterval × X) N := P.comp ContinuousMap.snd

/-- The map `S(V|[0, 1] × X) → [0, 1] × S(V)`. -/
def unitSphere (P : Proj X N) :
    C((P.comp (ContinuousMap.snd : C(unitInterval × X, X))).sphereBundle,
      unitInterval × P.sphereBundle) :=
  ⟨fun r => (r.1.1.1, P.sphereMap ContinuousMap.snd r),
    (continuous_fst.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (P.sphereMap ContinuousMap.snd).continuous⟩

end Proj

/-- The segment `[[(1 - t) W, t A], [-t T, 1]]` is injective when `A T = W` is. -/
theorem isUnit_gram_segment {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq γ] {W : Matrix β α ℂ} {Ar : Matrix β γ ℂ} {T : Matrix γ α ℂ}
    (hAT : Ar * T = W) (hW : IsUnit (Wᴴ * W)) (t : ℝ) :
    IsUnit ((fromBlocks (((1 - t : ℝ) : ℂ) • W) ((t : ℂ) • Ar) (-((t : ℂ) • T)) 1)ᴴ *
      fromBlocks (((1 - t : ℝ) : ℂ) • W) ((t : ℂ) • Ar) (-((t : ℂ) • T)) 1) := by
  rw [isUnit_gram_iff]
  intro y hy
  rw [fromBlocks_mulVec] at hy
  have h1 : (((1 - t : ℝ) : ℂ) • W) *ᵥ (y ∘ Sum.inl) + ((t : ℂ) • Ar) *ᵥ (y ∘ Sum.inr) = 0 :=
    funext fun i => by simpa using congrFun hy (Sum.inl i)
  have h2 : (-((t : ℂ) • T)) *ᵥ (y ∘ Sum.inl) + (1 : Matrix γ γ ℂ) *ᵥ (y ∘ Sum.inr) = 0 :=
    funext fun j => by simpa using congrFun hy (Sum.inr j)
  rw [one_mulVec, neg_mulVec, Matrix.smul_mulVec] at h2
  have hu : y ∘ Sum.inr = (t : ℂ) • (T *ᵥ (y ∘ Sum.inl)) := (neg_add_eq_zero.1 h2).symm
  rw [hu, Matrix.smul_mulVec, Matrix.smul_mulVec, mulVec_smul, mulVec_mulVec, hAT, smul_smul,
    ← add_smul] at h1
  have hc : ((1 - t : ℝ) : ℂ) + (t : ℂ) * (t : ℂ) ≠ 0 := by
    have : (0 : ℝ) < 1 - t + t * t := by nlinarith [sq_nonneg (t - 1 / 2)]
    intro h
    apply this.ne'
    exact_mod_cast h
  have hw : y ∘ Sum.inl = 0 := isUnit_gram_iff.1 hW _ ((smul_eq_zero.1 h1).resolve_left hc)
  rw [hw, mulVec_zero, smul_zero] at hu
  funext i
  rcases i with i | j
  · exact congrFun hw i
  · exact congrFun hu j

namespace SMap

variable {P : Proj X N} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]

/-! ### The reduction -/

/-- `(v̂_o q)_o`. -/
def linAr (A : SMap P ι κ) : C(P.sphereBundle, Matrix κ (Option (Fin N) × κ) ℂ) :=
  ⟨fun s => Matrix.of fun a oc => P.vhat oc.1 s * A.q s.1.1 a oc.2,
    continuous_pi fun a => continuous_pi fun oc => (P.vhat oc.1).continuous.mul
      ((A.q.continuous.matrix_elem a oc.2).comp P.sphereProj.continuous)⟩

/-- The coefficients `(T_o)_o` of `W = Σ_o v̂_o T_o`. -/
def linT (A : SMap P ι κ) : C(P.sphereBundle, Matrix (Option (Fin N) × κ) ι ℂ) :=
  ⟨fun s => Matrix.of fun oc b => P.linCoef (entryFun A.W oc.2 b) oc.1 s,
    continuous_pi fun _ => continuous_pi fun _ => (P.linCoef _ _).continuous⟩

theorem linAr_mul_linT (A : SMap P ι κ) (s : P.sphereBundle) :
    A.linAr s * A.linT s = A.W s := by
  ext a b
  conv_rhs => rw [← A.q_mul_W s]
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  have e := Proj.sum_vhat_mul_linCoef (entryFun A.W c b) s
  rw [entryFun_apply] at e
  rw [← e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun o _ => ?_
  change P.vhat o s * A.q s.1.1 a c * P.linCoef (entryFun A.W c b) o s = _
  ring

theorem q_mul_linAr (A : SMap P ι κ) (s : P.sphereBundle) :
    A.q s.1.1 * A.linAr s = A.linAr s := by
  ext a oc
  have e := congrFun (congrFun (A.q_mul_self s.1.1) a) oc.2
  rw [Matrix.mul_apply] at e
  rw [Matrix.mul_apply]
  change ∑ c, A.q s.1.1 a c * (P.vhat oc.1 s * A.q s.1.1 c oc.2) =
    P.vhat oc.1 s * A.q s.1.1 a oc.2
  rw [← e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

variable [DecidableEq κ]

/-- The reduction `[[0, A], [-T, 1]]`, with target projection `q ⊕ 1`. -/
def lin (A : SMap P ι κ) : SMap P (ι ⊕ (Option (Fin N) × κ)) (κ ⊕ (Option (Fin N) × κ)) where
  q := (A.addOne (Option (Fin N) × κ)).q
  W := ⟨fun s => fromBlocks 0 (A.linAr s) (-A.linT s) 1, Continuous.matrix_fromBlocks
    continuous_const A.linAr.continuous A.linT.continuous.neg continuous_const⟩
  q_mul_self := (A.addOne _).q_mul_self
  q_conjTranspose := (A.addOne _).q_conjTranspose
  q_mul_W s := by
    change fromBlocks _ _ _ _ * fromBlocks _ _ _ _ = fromBlocks _ _ _ _
    rw [fromBlocks_multiply, A.q_mul_linAr]; simp
  isUnit s := by
    have := isUnit_gram_segment (A.linAr_mul_linT s) (A.isUnit s) 1
    simpa using this
  trace_q := (A.addOne _).trace_q

theorem lin_W (A : SMap P ι κ) (s : P.sphereBundle) :
    A.lin.W s = fromBlocks 0 (A.linAr s) (-A.linT s) 1 := rfl

theorem lin_q (A : SMap P ι κ) (x : X) : A.lin.q x = fromBlocks (A.q x) 0 0 1 := rfl

omit [DecidableEq κ] in
theorem linT_congr {A B : SMap P ι κ} (h : ∀ s, A.W s = B.W s) (s : P.sphereBundle) :
    A.linT s = B.linT s := by
  have e : ∀ a b, entryFun A.W a b = entryFun B.W a b := fun _ _ => by ext r; simp [h]
  ext oc b
  change P.linCoef (entryFun A.W oc.2 b) oc.1 s = P.linCoef (entryFun B.W oc.2 b) oc.1 s
  rw [e]

omit [DecidableEq κ] in
theorem linAr_congr {A B : SMap P ι κ} (h : ∀ x, A.q x = B.q x) (s : P.sphereBundle) :
    A.linAr s = B.linAr s := by
  ext a oc
  change P.vhat oc.1 s * A.q s.1.1 a oc.2 = P.vhat oc.1 s * B.q s.1.1 a oc.2
  rw [h]

theorem lin_W_congr {A B : SMap P ι κ} (hq : ∀ x, A.q x = B.q x) (h : ∀ s, A.W s = B.W s)
    (s : P.sphereBundle) : A.lin.W s = B.lin.W s := by
  rw [lin_W, lin_W, linT_congr h, linAr_congr hq]

omit [DecidableEq κ] in
theorem linAr_pull (A : SMap P ι κ) (f : C(Y, X)) (s : (P.comp f).sphereBundle) :
    A.linAr (P.sphereMap f s) = (A.pull f).linAr s := by
  ext a oc
  change P.vhat oc.1 (P.sphereMap f s) * _ = (P.comp f).vhat oc.1 s * _
  rw [← Proj.vhat_comp_sphereMap]
  rfl

omit [DecidableEq κ] in
theorem linT_pull (A : SMap P ι κ) (f : C(Y, X)) (s : (P.comp f).sphereBundle) :
    A.linT (P.sphereMap f s) = (A.pull f).linT s := by
  ext ⟨o, c⟩ b
  cases o <;> rfl

theorem lin_pull (A : SMap P ι κ) (f : C(Y, X)) (s : (P.comp f).sphereBundle) :
    (A.lin.pull f).W s = (A.pull f).lin.W s := by
  rw [pull_W, lin_W, lin_W, linAr_pull, linT_pull]

omit [DecidableEq κ] in
theorem matHDeg_linT {d : ℕ} (A : SMap P ι κ) (h : P.MatHDeg (d + 1) A.W) :
    P.MatHDeg d A.linT := by
  rw [Proj.MatHDeg, Proj.matIn_iff_entryFun] at h ⊢
  intro oc b
  have e : entryFun A.linT oc b = P.linCoef (entryFun A.W oc.2 b) oc.1 := by ext s; rfl
  rw [e]
  exact Proj.linCoef_mem (h oc.2 b) oc.1

omit [DecidableEq κ] in
theorem matHDeg_linAr (A : SMap P ι κ) : P.MatHDeg 1 A.linAr := fun a oc =>
  ⟨P.vhat oc.1 * P.baseFun ⟨fun x => A.q x a oc.2, A.q.continuous.matrix_elem _ _⟩,
    Proj.hdeg_mono (by omega) (Proj.mul_mem_hdeg (Proj.vhat_mem_hdeg oc.1)
      (Proj.baseFun_mem_hdeg _ 0)), fun _ => rfl⟩

theorem matHDeg_lin {d e : ℕ} (A : SMap P ι κ) (h : P.MatHDeg (d + 1) A.W) (hd : d ≤ e)
    (he : 1 ≤ e) : P.MatHDeg e A.lin.W :=
  Proj.MatIn.fromBlocks (W₁ := fun _ => 0) (W₂ := A.linAr) (W₃ := fun s => -A.linT s)
    (W₄ := fun _ => 1) (fun _ => rfl) (Proj.MatIn.const (Proj.baseClosed_hdeg e) 0 fun _ => rfl)
    ((matHDeg_linAr A).mono he)
    (Proj.MatIn.neg (fun _ => rfl) ((A.matHDeg_linT h).mono hd))
    (Proj.MatIn.const (Proj.baseClosed_hdeg e) 1 fun _ => rfl)

theorem isLin_lin (A : SMap P ι κ) (hA : A.IsLin) : A.lin.IsLin :=
  (isLin_iff _).2 (matHDeg_lin A ((isLin_iff A).1 hA) (Nat.zero_le 1) le_rfl)

/-! ### Homotopies -/

omit [DecidableEq κ] in
/-- Injective clutching data over `[0, 1] × X` given by a homotopy of clutching functions with
the target projection of `A`. -/
def ofHom (A : SMap P ι κ) (F : C(unitInterval × P.sphereBundle, Matrix κ ι ℂ))
    (hF : ∀ t s, A.q s.1.1 * F (t, s) = F (t, s))
    (hu : ∀ t s, IsUnit ((F (t, s))ᴴ * F (t, s))) :
    SMap (P.comp (ContinuousMap.snd : C(unitInterval × X, X))) ι κ where
  q := A.q.comp ContinuousMap.snd
  W := F.comp P.unitSphere
  q_mul_self p := A.q_mul_self p.2
  q_conjTranspose p := A.q_conjTranspose p.2
  q_mul_W r := hF r.1.1.1 (P.sphereMap ContinuousMap.snd r)
  isUnit r := hu r.1.1.1 (P.sphereMap ContinuousMap.snd r)
  trace_q p := A.trace_q p.2

omit [DecidableEq κ] in
theorem ofHom_W (A : SMap P ι κ) (F : C(unitInterval × P.sphereBundle, Matrix κ ι ℂ)) (hF hu)
    (r : (P.comp (ContinuousMap.snd : C(unitInterval × X, X))).sphereBundle) :
    (A.ofHom F hF hu).W r = F (r.1.1.1, P.sphereMap ContinuousMap.snd r) := rfl

omit [DecidableEq κ] in
theorem ofHom_pull (A : SMap P ι κ) (F : C(unitInterval × P.sphereBundle, Matrix κ ι ℂ)) (hF hu)
    (t : unitInterval) (s : P.sphereBundle) :
    ((A.ofHom F hF hu).pull (unitIncl X t)).W s = F (t, s) := rfl

omit [DecidableEq κ] in
/-- `A` and `B` are joined by injective clutching data over `[0, 1] × X` with constant target
projection, whose clutching function satisfies `Φ`. -/
def Joined
    (Φ : ((P.comp (ContinuousMap.snd : C(unitInterval × X, X))).sphereBundle →
      Matrix κ ι ℂ) → Prop) (A B : SMap P ι κ) : Prop :=
  (∀ x, B.q x = A.q x) ∧ ∃ H : SMap (P.comp (ContinuousMap.snd : C(unitInterval × X, X))) ι κ,
    Φ H.W ∧ (∀ p : unitInterval × X, H.q p = A.q p.2) ∧
    (∀ s, (H.pull (unitIncl X 0)).W s = A.W s) ∧ ∀ s, (H.pull (unitIncl X 1)).W s = B.W s

omit [DecidableEq κ] in
/-- Chains of such homotopies, in either direction. -/
def Chain
    (Φ : ((P.comp (ContinuousMap.snd : C(unitInterval × X, X))).sphereBundle →
      Matrix κ ι ℂ) → Prop) : SMap P ι κ → SMap P ι κ → Prop :=
  Relation.ReflTransGen fun A B => Joined Φ A B ∨ Joined Φ B A

section Chain

omit [DecidableEq κ]

variable {Φ Ψ : ((P.comp (ContinuousMap.snd : C(unitInterval × X, X))).sphereBundle →
  Matrix κ ι ℂ) → Prop}

theorem Chain.single {A B : SMap P ι κ} (h : Joined Φ A B) : Chain Φ A B :=
  Relation.ReflTransGen.single (Or.inl h)

theorem Chain.single_symm {A B : SMap P ι κ} (h : Joined Φ B A) : Chain Φ A B :=
  Relation.ReflTransGen.single (Or.inr h)

theorem Chain.trans {A B C : SMap P ι κ} (h : Chain Φ A B) (h' : Chain Φ B C) : Chain Φ A C :=
  Relation.ReflTransGen.trans h h'

theorem Chain.q_eq {A B : SMap P ι κ} (h : Chain Φ A B) (x : X) : B.q x = A.q x := by
  induction h with
  | refl => rfl
  | tail _ hBC ih =>
    rcases hBC with h | h
    · exact (h.1 x).trans ih
    · exact (h.1 x).symm.trans ih

theorem Joined.mono (hΦ : ∀ W, Φ W → Ψ W) {A B : SMap P ι κ} (h : Joined Φ A B) :
    Joined Ψ A B := by
  obtain ⟨hq, H, hH, h'⟩ := h
  exact ⟨hq, H, hΦ _ hH, h'⟩

theorem Chain.mono (hΦ : ∀ W, Φ W → Ψ W) {A B : SMap P ι κ} (h : Chain Φ A B) : Chain Ψ A B :=
  Relation.ReflTransGen.mono (fun _ _ (h : Joined Φ _ _ ∨ Joined Φ _ _) =>
    h.imp (Joined.mono hΦ) (Joined.mono hΦ)) _ _ h

theorem Chain.lift {ι' κ' : Type} [Fintype ι'] [Fintype κ'] [DecidableEq ι']
    {Ψ : ((P.comp (ContinuousMap.snd : C(unitInterval × X, X))).sphereBundle →
      Matrix κ' ι' ℂ) → Prop} (F : SMap P ι κ → SMap P ι' κ')
    (hF : ∀ A B, Joined Φ A B → Joined Ψ (F A) (F B)) {A B : SMap P ι κ} (h : Chain Φ A B) :
    Chain Ψ (F A) (F B) :=
  Relation.ReflTransGen.lift F (fun A B (h : Joined Φ A B ∨ Joined Φ B A) =>
    h.imp (hF A B) (hF B A)) _ _ h

end Chain

/-- The reduction of a homotopy is a homotopy of the reductions. -/
theorem Joined.lin {d : ℕ} {A B : SMap P ι κ}
    (h : Joined ((P.comp (ContinuousMap.snd : C(unitInterval × X, X))).MatHDeg (d + 2)) A B) :
    Joined ((P.comp (ContinuousMap.snd : C(unitInterval × X, X))).MatHDeg (d + 1)) A.lin B.lin := by
  obtain ⟨hq, H, hH, hHq, h0, h1⟩ := h
  refine ⟨fun x => by rw [lin_q, lin_q, hq], H.lin, matHDeg_lin H hH (by omega) (by omega),
    fun p => by rw [lin_q, lin_q, hHq], fun s => ?_, fun s => ?_⟩
  · rw [lin_pull]
    exact lin_W_congr (B := A) (fun x => hHq (0, x)) h0 s
  · rw [lin_pull]
    exact lin_W_congr (B := B) (fun x => (hHq (1, x)).trans (hq x).symm) h1 s

variable [CompactSpace X] [T2Space X]

omit [DecidableEq κ] in
theorem nuLin_eq_of_joined (hP : P.IsLine) {A B : SMap P ι κ}
    (h : Joined ((P.comp (ContinuousMap.snd : C(unitInterval × X, X))).MatHDeg 1) A B) :
    A.nuLin hP = B.nuLin hP := by
  obtain ⟨-, H, hH, -, h0, h1⟩ := h
  exact nuLin_eq_of_homotopy hP H ((isLin_iff H).2 hH) A B h0 h1

omit [DecidableEq κ] in
theorem nuLin_eq_of_chain_one (hP : P.IsLine) {A B : SMap P ι κ}
    (h : Chain ((P.comp (ContinuousMap.snd : C(unitInterval × X, X))).MatHDeg 1) A B) :
    A.nuLin hP = B.nuLin hP := by
  induction h with
  | refl => rfl
  | tail _ hBC ih =>
    rcases hBC with h | h
    · exact ih.trans (nuLin_eq_of_joined hP h)
    · exact ih.trans (nuLin_eq_of_joined hP h).symm

/-- The reduction of linear clutching data has the same `ν`: it is joined to `W ⊕ 1` by the
linear segment `[[(1 - t) W, t A], [-t T, 1]]`. -/
theorem nuLin_lin (hP : P.IsLine) (A : SMap P ι κ) (hA : A.IsLin) :
    A.lin.nuLin hP = A.nuLin hP := by
  have hW := (isLin_iff A).1 hA
  have ht : Continuous fun r : unitInterval × P.sphereBundle => ((r.1 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)
  have ht' : Continuous fun r : unitInterval × P.sphereBundle => ((1 - r.1 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp
      (continuous_const.sub (continuous_subtype_val.comp continuous_fst))
  let F : C(unitInterval × P.sphereBundle,
      Matrix (κ ⊕ (Option (Fin N) × κ)) (ι ⊕ (Option (Fin N) × κ)) ℂ) :=
    ⟨fun r => fromBlocks (((1 - r.1 : ℝ) : ℂ) • A.W r.2) (((r.1 : ℝ) : ℂ) • A.linAr r.2)
      (-(((r.1 : ℝ) : ℂ) • A.linT r.2)) 1,
      Continuous.matrix_fromBlocks (ht'.smul (A.W.continuous.comp continuous_snd))
        (ht.smul (A.linAr.continuous.comp continuous_snd))
        (ht.smul (A.linT.continuous.comp continuous_snd)).neg continuous_const⟩
  have hF : ∀ t s, A.lin.q s.1.1 * F (t, s) = F (t, s) := fun t s => by
    change fromBlocks (A.q s.1.1) 0 0 1 * fromBlocks _ _ _ _ = fromBlocks _ _ _ _
    rw [fromBlocks_multiply, Matrix.mul_smul, Matrix.mul_smul, A.q_mul_W, A.q_mul_linAr]
    simp
  have hu : ∀ t s, IsUnit ((F (t, s))ᴴ * F (t, s)) := fun t s =>
    isUnit_gram_segment (A.linAr_mul_linT s) (A.isUnit s) t
  have hJ : Joined ((P.comp (ContinuousMap.snd : C(unitInterval × X, X))).MatHDeg 1)
      (A.addOne (Option (Fin N) × κ)) A.lin := by
    refine ⟨fun _ => rfl, A.lin.ofHom F hF hu, ?_, fun _ => rfl, fun s => ?_, fun s => ?_⟩
    · have hg := Proj.baseClosed_hdeg (P := P.comp (ContinuousMap.snd :
        C(unitInterval × X, X))) 1
      refine Proj.MatIn.fromBlocks (fun r => ?_)
        (Proj.MatIn.base_smul hg ⟨fun p => ((1 - p.1 : ℝ) : ℂ), by fun_prop⟩ (fun r => rfl)
          (hW.comp _))
        (Proj.MatIn.base_smul hg ⟨fun p => ((p.1 : ℝ) : ℂ), by fun_prop⟩ (fun r => rfl)
          ((matHDeg_linAr A).comp _))
        (Proj.MatIn.neg (fun r => rfl) (Proj.MatIn.base_smul hg
          ⟨fun p => ((p.1 : ℝ) : ℂ), by fun_prop⟩ (fun r => rfl)
          (((A.matHDeg_linT hW).mono (Nat.zero_le 1)).comp _)))
        (Proj.MatIn.const hg 1 fun _ => rfl)
      rfl
    · change F (0, s) = fromBlocks (A.W s) 0 0 1
      simp [F]
    · change F (1, s) = fromBlocks 0 (A.linAr s) (-A.linT s) 1
      simp [F]
  rw [← nuLin_addOne hP A hA (Option (Fin N) × κ)]
  exact (nuLin_eq_of_joined hP hJ).symm

/-- `ν` agrees at the ends of a chain of homotopies of bounded degree with linear ends. -/
theorem nuLin_eq_of_chain_hdeg (hP : P.IsLine) (d : ℕ) :
    ∀ {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {A B : SMap P ι κ},
      A.IsLin → B.IsLin →
      Chain ((P.comp (ContinuousMap.snd : C(unitInterval × X, X))).MatHDeg (d + 1)) A B →
      A.nuLin hP = B.nuLin hP := by
  induction d with
  | zero => intro ι κ _ _ _ _ A B _ _ h; exact nuLin_eq_of_chain_one hP h
  | succ d ih =>
    intro ι κ _ _ _ _ A B hA hB h
    have h' := Chain.lift SMap.lin (fun A B h => Joined.lin h) h
    rw [← nuLin_lin hP A hA, ← nuLin_lin hP B hB]
    exact ih (isLin_lin A hA) (isLin_lin B hB) h'

/-! ### Multiplication by `v` -/

omit [CompactSpace X] [T2Space X] in
/-- `v W ⊕ 1`. -/
def vmulOne (hP : P.IsLine) (A : SMap P ι κ) : SMap P (ι ⊕ κ) ((Fin N × κ) ⊕ κ) :=
  (A.vmul hP).addOne κ

omit [CompactSpace X] [T2Space X] in
theorem vmulOne_W (hP : P.IsLine) (A : SMap P ι κ) (s : P.sphereBundle) :
    (A.vmulOne hP).W s = fromBlocks (vcol κ (Proj.sphVec s) * A.W s) 0 0 1 := rfl

omit [CompactSpace X] [T2Space X] in
theorem vmulOne_q (hP : P.IsLine) (A : SMap P ι κ) (x : X) :
    (A.vmulOne hP).q x = fromBlocks (P x ⊗ₖ A.q x) 0 0 1 := rfl

omit [CompactSpace X] [T2Space X] in
/-- Multiplying a homotopy by `v` lowers its order. -/
theorem Joined.vmulOne (hP : P.IsLine) {m : ℕ} {A B : SMap P ι κ}
    (h : Joined ((P.comp (ContinuousMap.snd : C(unitInterval × X, X))).MatHTame (m + 1)) A B) :
    Joined ((P.comp (ContinuousMap.snd : C(unitInterval × X, X))).MatHTame m) (A.vmulOne hP)
      (B.vmulOne hP) := by
  obtain ⟨hq, H, hH, hHq, h0, h1⟩ := h
  have hg := Proj.baseClosed_htame (P := P.comp (ContinuousMap.snd : C(unitInterval × X, X))) m
  refine ⟨fun x => by rw [vmulOne_q, vmulOne_q, hq], H.vmulOne (hP.comp _),
    Proj.MatIn.fromBlocks (fun r => vmulOne_W _ H r)
      (Proj.MatHTame.vcol_mul (fun _ => rfl) hH) (Proj.MatIn.const hg 0 fun _ => rfl)
      (Proj.MatIn.const hg 0 fun _ => rfl) (Proj.MatIn.const hg 1 fun _ => rfl),
    fun p => by rw [vmulOne_q, vmulOne_q, hHq]; rfl, fun s => ?_, fun s => ?_⟩
  · exact congrArg (fun M => fromBlocks (vcol κ (Proj.sphVec s) * M) 0 0 1) (h0 s)
  · exact congrArg (fun M => fromBlocks (vcol κ (Proj.sphVec s) * M) 0 0 1) (h1 s)

omit [CompactSpace X] [T2Space X] in
theorem isLin_thetaExt (hP : P.IsLine) (A : SMap P ι κ) (hA : A.IsLin) :
    (A.thetaExt hP).IsLin :=
  ((A.thetaExt hP).isLin_of
    (fun s => fromCols (fromRows 0 (-A.wPlus s)) (fromRows 0 (1 - A.q s.1.1)))
    (fun s => fromCols (fromRows 0 (-A.wMinus s))
      (fromRows (vcol κ (Proj.sphVec s) * A.q s.1.1) 0)) fun c s => by
      rw [thetaExt_W, hA, Proj.sphVec_sphRot, vcol_smul, Proj.sphRot_fst]
      ext (i | i) (j | j) <;> simp [Matrix.smul_mul]; ring).1

end SMap

/-- The homotopy `[[(1 - t) V W, t V q], [-t W, 1 - t q]]` is injective, for an isometry `V`. -/
theorem isUnit_gram_cancel {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ] [DecidableEq α]
    [DecidableEq κ] {V : Matrix β κ ℂ} {W : Matrix κ α ℂ} {q : Matrix κ κ ℂ}
    (hV : Vᴴ * V = 1) (hq : q * q = q) (hqW : q * W = W) (hW : IsUnit (Wᴴ * W)) (t : ℝ) :
    IsUnit ((fromBlocks (((1 - t : ℝ) : ℂ) • (V * W)) ((t : ℂ) • (V * q)) (-((t : ℂ) • W))
      (1 - (t : ℂ) • q))ᴴ * fromBlocks (((1 - t : ℝ) : ℂ) • (V * W)) ((t : ℂ) • (V * q))
      (-((t : ℂ) • W)) (1 - (t : ℂ) • q)) := by
  rw [isUnit_gram_iff]
  intro y hy
  rw [fromBlocks_mulVec] at hy
  set y₁ := y ∘ Sum.inl
  set y₂ := y ∘ Sum.inr
  have h1 : (((1 - t : ℝ) : ℂ) • (V * W)) *ᵥ y₁ + ((t : ℂ) • (V * q)) *ᵥ y₂ = 0 :=
    funext fun i => by simpa using congrFun hy (Sum.inl i)
  have h2 : (-((t : ℂ) • W)) *ᵥ y₁ + (1 - (t : ℂ) • q) *ᵥ y₂ = 0 :=
    funext fun j => by simpa using congrFun hy (Sum.inr j)
  rw [neg_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec, one_mulVec, Matrix.smul_mulVec] at h2
  -- `q y₂ = y₂`
  have h2q := congrArg (q *ᵥ ·) h2
  simp only [mulVec_add, mulVec_neg, mulVec_smul, mulVec_sub, mulVec_mulVec, hq, hqW,
    mulVec_zero] at h2q
  have hy₂ : q *ᵥ y₂ = y₂ := by
    have := congrArg₂ (· - ·) h2 h2q
    simp only [sub_zero] at this
    have e : y₂ - q *ᵥ y₂ = 0 := by rw [← this]; abel
    exact (sub_eq_zero.1 e).symm
  rw [hy₂] at h2
  -- apply `Vᴴ` to the first row
  have h1v := congrArg (Vᴴ *ᵥ ·) h1
  simp only [Matrix.smul_mulVec, mulVec_add, mulVec_smul, mulVec_mulVec, mulVec_zero] at h1v
  rw [← Matrix.mul_assoc, hV, Matrix.one_mul, ← Matrix.mul_assoc, hV, Matrix.one_mul,
    hy₂] at h1v
  have key : (((1 - t : ℝ) : ℂ) * ((1 - t : ℝ) : ℂ) + (t : ℂ) * (t : ℂ)) • (W *ᵥ y₁) =
      ((1 - t : ℝ) : ℂ) • (((1 - t : ℝ) : ℂ) • (W *ᵥ y₁) + (t : ℂ) • y₂) -
        (t : ℂ) • (-((t : ℂ) • (W *ᵥ y₁)) + (y₂ - (t : ℂ) • y₂)) := by
    push_cast
    module
  rw [h1v, h2, smul_zero, smul_zero, sub_zero] at key
  have hc : ((1 - t : ℝ) : ℂ) * ((1 - t : ℝ) : ℂ) + (t : ℂ) * (t : ℂ) ≠ 0 := by
    have : (0 : ℝ) < (1 - t) * (1 - t) + t * t := by nlinarith [sq_nonneg (t - 1 / 2)]
    intro h
    apply this.ne'
    exact_mod_cast h
  have hu0 : W *ᵥ y₁ = 0 := (smul_eq_zero.1 key).resolve_left hc
  have hy₁ : y₁ = 0 := isUnit_gram_iff.1 hW _ hu0
  rw [hu0, smul_zero, zero_add] at h1v
  rw [hu0, smul_zero, neg_zero, zero_add] at h2
  have hy₂0 : y₂ = 0 := by
    have e : y₂ = (y₂ - (t : ℂ) • y₂) + (t : ℂ) • y₂ := by abel
    rw [e, h2, h1v, add_zero]
  funext i
  rcases i with i | j
  · exact congrFun hy₁ i
  · exact congrFun hy₂0 j

namespace SMap

variable {P : Proj X N} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem fromCols_fromRows_eq_fromBlocks {α β γ δ : Type} (a : Matrix α γ ℂ)
    (b : Matrix α δ ℂ) (c : Matrix β γ ℂ) (d : Matrix β δ ℂ) :
    fromCols (fromRows a c) (fromRows b d) = fromBlocks a b c d := by
  ext (i | i) (j | j) <;> rfl

/-- **Cancellation.** For linear `W`, `v W ⊕ 1` is joined to `[[0, v q], [-W, 1 - q]]` by
`[[(1 - t) v W, t v q], [-t W, 1 - t q]]`. -/
theorem joined_vmulOne_thetaExt (hP : P.IsLine) (A : SMap P ι κ) (hA : A.IsLin) :
    Joined ((P.comp (ContinuousMap.snd : C(unitInterval × X, X))).MatHDeg 2) (A.vmulOne hP)
      (A.thetaExt hP) := by
  have hW := (isLin_iff A).1 hA
  have ht : Continuous fun r : unitInterval × P.sphereBundle => ((r.1 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)
  have ht' : Continuous fun r : unitInterval × P.sphereBundle => ((1 - r.1 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp
      (continuous_const.sub (continuous_subtype_val.comp continuous_fst))
  have hv : Continuous fun r : unitInterval × P.sphereBundle => vcol κ (Proj.sphVec r.2) :=
    (continuous_vcol Proj.continuous_sphVec).comp continuous_snd
  have hq : Continuous fun r : unitInterval × P.sphereBundle => A.q r.2.1.1 :=
    A.q.continuous.comp (P.sphereProj.continuous.comp continuous_snd)
  let F : C(unitInterval × P.sphereBundle, Matrix ((Fin N × κ) ⊕ κ) (ι ⊕ κ) ℂ) :=
    ⟨fun r => fromBlocks (((1 - r.1 : ℝ) : ℂ) • (vcol κ (Proj.sphVec r.2) * A.W r.2))
      (((r.1 : ℝ) : ℂ) • (vcol κ (Proj.sphVec r.2) * A.q r.2.1.1)) (-(((r.1 : ℝ) : ℂ) • A.W r.2))
      (1 - ((r.1 : ℝ) : ℂ) • A.q r.2.1.1),
      Continuous.matrix_fromBlocks (ht'.smul (hv.matrix_mul (A.W.continuous.comp continuous_snd)))
        (ht.smul (hv.matrix_mul hq)) (ht.smul (A.W.continuous.comp continuous_snd)).neg
        (continuous_const.sub (ht.smul hq))⟩
  have hF : ∀ t s, (A.vmulOne hP).q s.1.1 * F (t, s) = F (t, s) := fun t s => by
    have h := (projThomSIso hP A.q A.q_mul_self A.q_conjTranspose).q_mul_U s
    change (P s.1.1 ⊗ₖ A.q s.1.1) * (vcol κ (Proj.sphVec s) * A.q s.1.1) =
      vcol κ (Proj.sphVec s) * A.q s.1.1 at h
    have h' := (A.vmul hP).q_mul_W s
    change (P s.1.1 ⊗ₖ A.q s.1.1) * (vcol κ (Proj.sphVec s) * A.W s) =
      vcol κ (Proj.sphVec s) * A.W s at h'
    change fromBlocks (P s.1.1 ⊗ₖ A.q s.1.1) 0 0 1 * fromBlocks _ _ _ _ = fromBlocks _ _ _ _
    rw [fromBlocks_multiply, Matrix.mul_smul, Matrix.mul_smul, h, h']
    simp
  have hu : ∀ t s, IsUnit ((F (t, s))ᴴ * F (t, s)) := fun t s =>
    isUnit_gram_cancel (vcol_conjTranspose_mul (Proj.sphVec_dotProduct s)) (A.q_mul_self _)
      (A.q_mul_W s) (A.isUnit s) t
  refine ⟨fun _ => rfl, (A.vmulOne hP).ofHom F hF hu, ?_, fun _ => rfl,
    fun (s : P.sphereBundle) => ?_, fun (s : P.sphereBundle) => ?_⟩
  · have hg := Proj.baseClosed_hdeg (P := P.comp (ContinuousMap.snd : C(unitInterval × X, X)))
    have hvc := Proj.matHDeg_vcol (P := P.comp (ContinuousMap.snd : C(unitInterval × X, X)))
      κ (W := fun r => vcol κ (Proj.sphVec r)) fun _ => rfl
    have hW' := hW.comp (ContinuousMap.snd : C(unitInterval × X, X))
    have h1 : (P.comp (ContinuousMap.snd : C(unitInterval × X, X))).MatHDeg 2
        fun r => vcol κ (Proj.sphVec r) * A.W (P.sphereMap ContinuousMap.snd r) :=
      Proj.MatHDeg.mul (d := 1) (e := 1) (W₁ := fun r => vcol κ (Proj.sphVec r))
        (W₂ := fun r => A.W (P.sphereMap ContinuousMap.snd r)) (fun _ => rfl) hvc hW'
    have h2 : (P.comp (ContinuousMap.snd : C(unitInterval × X, X))).MatHDeg 2
        fun r => vcol κ (Proj.sphVec r) * (((r.1.1.1 : ℝ) : ℂ) • A.q r.1.1.2) :=
      Proj.MatHDeg.mul (d := 1) (e := 1) (W₁ := fun r => vcol κ (Proj.sphVec r))
        (W₂ := fun r => ((r.1.1.1 : ℝ) : ℂ) • A.q r.1.1.2) (fun _ => rfl) hvc
        (Proj.MatIn.base (hg 1) ⟨fun p => ((p.1 : ℝ) : ℂ) • A.q p.2, by fun_prop⟩
          fun _ => rfl)
    refine Proj.MatIn.fromBlocks
      (W₁ := fun r => ((1 - r.1.1.1 : ℝ) : ℂ) •
        (vcol κ (Proj.sphVec r) * A.W (P.sphereMap ContinuousMap.snd r)))
      (W₂ := fun r => vcol κ (Proj.sphVec r) * (((r.1.1.1 : ℝ) : ℂ) • A.q r.1.1.2))
      (W₃ := fun r => -(((r.1.1.1 : ℝ) : ℂ) • A.W (P.sphereMap ContinuousMap.snd r)))
      (W₄ := fun r => 1 - ((r.1.1.1 : ℝ) : ℂ) • A.q r.1.1.2) (fun r => ?_)
      (Proj.MatIn.base_smul (hg 2) ⟨fun p => ((1 - p.1 : ℝ) : ℂ), by fun_prop⟩
        (fun _ => rfl) h1) h2
      (Proj.MatIn.neg (fun _ => rfl) (Proj.MatIn.base_smul (hg 2)
        ⟨fun p => ((p.1 : ℝ) : ℂ), by fun_prop⟩ (fun _ => rfl) (hW'.mono (by omega))))
      (Proj.MatIn.base (hg 2) ⟨fun p => 1 - ((p.1 : ℝ) : ℂ) • A.q p.2, by fun_prop⟩
        fun _ => rfl)
    change fromBlocks _ _ _ _ = fromBlocks _ _ _ _
    rw [Matrix.mul_smul]
    rfl
  · change F (0, s) = fromBlocks (vcol κ (Proj.sphVec s) * A.W s) 0 0 1
    simp [F]
  · change F (1, s) = (A.thetaExt hP).W s
    rw [thetaExt_W, fromCols_fromRows_eq_fromBlocks]
    simp [F]

variable [CompactSpace X] [T2Space X]

omit [DecidableEq κ] [CompactSpace X] [T2Space X] in
theorem Chain.exists_hdeg {A B : SMap P ι κ}
    (h : Chain ((P.comp (ContinuousMap.snd : C(unitInterval × X, X))).MatHTame 0) A B) :
    ∃ d, Chain ((P.comp (ContinuousMap.snd : C(unitInterval × X, X))).MatHDeg (d + 1)) A B := by
  have hJ : ∀ {A B : SMap P ι κ},
      Joined ((P.comp (ContinuousMap.snd : C(unitInterval × X, X))).MatHTame 0) A B →
      ∃ e, Joined ((P.comp (ContinuousMap.snd : C(unitInterval × X, X))).MatHDeg (e + 1))
        A B := by
    rintro A B ⟨hq, H, hH, h'⟩
    obtain ⟨e, he⟩ := Proj.matHTame_zero_iff.1 hH
    exact ⟨e, hq, H, he.mono (by omega), h'⟩
  have hm : ∀ {a b : ℕ} (W : (P.comp (ContinuousMap.snd :
      C(unitInterval × X, X))).sphereBundle → Matrix κ ι ℂ), a ≤ b →
      (P.comp (ContinuousMap.snd : C(unitInterval × X, X))).MatHDeg (a + 1) W →
      (P.comp (ContinuousMap.snd : C(unitInterval × X, X))).MatHDeg (b + 1) W :=
    fun W hab hW => hW.mono (by omega)
  induction h with
  | refl => exact ⟨0, Relation.ReflTransGen.refl⟩
  | tail _ hBC ih =>
    obtain ⟨d, hd⟩ := ih
    rcases hBC with hBC | hBC
    · obtain ⟨e, he⟩ := hJ hBC
      exact ⟨d + e, (hd.mono fun W => hm W (by omega)).tail
        (Or.inl (he.mono fun W => hm W (by omega)))⟩
    · obtain ⟨e, he⟩ := hJ hBC
      exact ⟨d + e, (hd.mono fun W => hm W (by omega)).tail
        (Or.inr (he.mono fun W => hm W (by omega)))⟩

/-- `ν` agrees at the ends of a chain of homotopies of finite order with linear ends. -/
theorem nuLin_eq_of_chain_htame (hP : P.IsLine) (m : ℕ) :
    ∀ {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {A B : SMap P ι κ},
      A.IsLin → B.IsLin →
      Chain ((P.comp (ContinuousMap.snd : C(unitInterval × X, X))).MatHTame m) A B →
      A.nuLin hP = B.nuLin hP := by
  induction m with
  | zero =>
    intro ι κ _ _ _ _ A B hA hB h
    obtain ⟨d, hd⟩ := Chain.exists_hdeg h
    exact nuLin_eq_of_chain_hdeg hP d hA hB hd
  | succ m ih =>
    intro ι κ _ _ _ _ A B hA hB h
    have h1 := Chain.lift (fun A => A.vmulOne hP) (fun _ _ h => Joined.vmulOne hP h) h
    have hT : ∀ C : SMap P ι κ, C.IsLin → Joined
        ((P.comp (ContinuousMap.snd : C(unitInterval × X, X))).MatHTame m)
        (C.vmulOne hP) (C.thetaExt hP) := fun C hC =>
      (joined_vmulOne_thetaExt hP C hC).mono fun _ hW => hW.matHTame m
    have h2 : Chain ((P.comp (ContinuousMap.snd : C(unitInterval × X, X))).MatHTame m)
        (A.thetaExt hP) (B.thetaExt hP) :=
      ((Chain.single_symm (hT A hA)).trans h1).trans (Chain.single (hT B hB))
    have e := ih (isLin_thetaExt hP A hA) (isLin_thetaExt hP B hB) h2
    rw [nuLin_thetaExt hP A hA, nuLin_thetaExt hP B hB] at e
    have hq : (⟨A.q, A.q_mul_self⟩ : IdemFamily X κ) = ⟨B.q, B.q_mul_self⟩ := by
      have : A.q = B.q := ContinuousMap.ext fun x => (Chain.q_eq h x).symm
      cases A; cases B; cases this; rfl
    rw [hq] at e
    exact add_right_cancel e

section Approx

attribute [local instance] Matrix.normedAddCommGroup

/-- **Homotopy invariance of `ν`.** Linear clutching data joined by injective clutching data over
`[0, 1] × X` with constant target projection have the same `ν`: the homotopy is uniformly
approximated, with the same ends, by one of finite order. -/
theorem nuLin_eq_of_joined_true (hP : P.IsLine) {A B : SMap P ι κ} (hA : A.IsLin)
    (hB : B.IsLin) (h : Joined (fun _ => True) A B) : A.nuLin hP = B.nuLin hP := by
  classical
  obtain ⟨hq, H, -, hHq, h0, h1⟩ := h
  have hQ : P.cyl.IsLine := hP.comp _
  obtain ⟨δ, hδ, hnear⟩ := exists_isUnit_gram_of_near H.W H.isUnit
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (f := fun p : unitInterval × X => ∑ a, ∑ c, ‖H.q p a c‖)
    (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun c _ =>
      (H.q.continuous.matrix_elem a c).norm).continuousOn
  set ε := δ / (2 * (|C| + 1)) with hε
  have hC1 : 0 < 2 * (|C| + 1) := by positivity
  have hε0 : 0 < ε := div_pos hδ hC1
  have hCε : |C| * (2 * ε) < δ := by
    have e : 2 * ε * (|C| + 1) = δ := by rw [hε]; field_simp
    nlinarith [abs_nonneg C]
  choose g hg hgε using fun a b => Proj.exists_tame_near (entryFun H.W a b) hε0
  let G : C(P.cyl.sphereBundle, Matrix κ ι ℂ) := ⟨fun r => Matrix.of fun a b => g a b r,
    continuous_pi fun a => continuous_pi fun b => (g a b).continuous⟩
  let e0 : C(P.cyl.sphereBundle, P.cyl.sphereBundle) :=
    (P.cyl.sphereMap (unitIncl X 0)).comp (P.sphereMap ContinuousMap.snd)
  let e1 : C(P.cyl.sphereBundle, P.cyl.sphereBundle) :=
    (P.cyl.sphereMap (unitIncl X 1)).comp (P.sphereMap ContinuousMap.snd)
  let tf : C(unitInterval × X, ℂ) := ⟨fun p => ((p.1 : ℝ) : ℂ), by fun_prop⟩
  let tf' : C(unitInterval × X, ℂ) := ⟨fun p => ((1 - p.1 : ℝ) : ℂ), by fun_prop⟩
  let D : C(P.cyl.sphereBundle, Matrix κ ι ℂ) :=
    ⟨fun r => G r + tf' r.1.1 • (A.W (P.sphereMap ContinuousMap.snd r) - G (e0 r)) +
      tf r.1.1 • (B.W (P.sphereMap ContinuousMap.snd r) - G (e1 r)), by
      have hπ := (P.sphereMap (ContinuousMap.snd : C(unitInterval × X, X))).continuous
      have hb : Continuous fun r : P.cyl.sphereBundle => r.1.1 := P.cyl.sphereProj.continuous
      have c1 : Continuous fun r : P.cyl.sphereBundle =>
          tf' r.1.1 • (A.W (P.sphereMap ContinuousMap.snd r) - G (e0 r)) :=
        (tf'.continuous.comp hb).smul
          ((A.W.continuous.comp hπ).sub (G.continuous.comp e0.continuous))
      have c2 : Continuous fun r : P.cyl.sphereBundle =>
          tf r.1.1 • (B.W (P.sphereMap ContinuousMap.snd r) - G (e1 r)) :=
        (tf.continuous.comp hb).smul
          ((B.W.continuous.comp hπ).sub (G.continuous.comp e1.continuous))
      exact (G.continuous.add c1).add c2⟩
  have hH0 : ∀ r : P.cyl.sphereBundle, A.W (P.sphereMap ContinuousMap.snd r) = H.W (e0 r) :=
    fun r => (h0 _).symm
  have hH1 : ∀ r : P.cyl.sphereBundle, B.W (P.sphereMap ContinuousMap.snd r) = H.W (e1 r) :=
    fun r => (h1 _).symm
  -- closeness
  have hclose : ∀ r a b, ‖(H.q r.1.1 * D r) a b - H.W r a b‖ < δ := by
    intro r a b
    have ht0 : (0 : ℝ) ≤ r.1.1.1 := r.1.1.1.2.1
    have ht1 : (r.1.1.1 : ℝ) ≤ 1 := r.1.1.1.2.2
    have e : (H.q r.1.1 * D r) a b - H.W r a b = ∑ c, H.q r.1.1 a c *
        ((g c b r - H.W r c b) + tf' r.1.1 * (H.W (e0 r) c b - g c b (e0 r)) +
          tf r.1.1 * (H.W (e1 r) c b - g c b (e1 r))) := by
      conv_lhs => rw [← H.q_mul_W r]
      rw [← Matrix.sub_apply, ← Matrix.mul_sub, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun c _ => ?_
      congr 1
      change (G r + tf' r.1.1 • (A.W _ - G (e0 r)) + tf r.1.1 • (B.W _ - G (e1 r)) - H.W r) c b
        = _
      rw [hH0, hH1]
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      change g c b r + tf' r.1.1 * (H.W (e0 r) c b - g c b (e0 r)) +
        tf r.1.1 * (H.W (e1 r) c b - g c b (e1 r)) - H.W r c b = _
      ring
    have hD : ∀ c, ‖(g c b r - H.W r c b) + tf' r.1.1 * (H.W (e0 r) c b - g c b (e0 r)) +
        tf r.1.1 * (H.W (e1 r) c b - g c b (e1 r))‖ ≤ 2 * ε := fun c => by
      have n1 : ‖g c b r - H.W r c b‖ ≤ ε := by
        rw [norm_sub_rev]; exact (hgε c b r).le
      have n2 : ‖H.W (e0 r) c b - g c b (e0 r)‖ ≤ ε := (hgε c b (e0 r)).le
      have n3 : ‖H.W (e1 r) c b - g c b (e1 r)‖ ≤ ε := (hgε c b (e1 r)).le
      have t1 : ‖tf' r.1.1‖ = 1 - r.1.1.1 := by
        change ‖((1 - r.1.1.1 : ℝ) : ℂ)‖ = _
        rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      have t2 : ‖tf r.1.1‖ = r.1.1.1 := by
        change ‖((r.1.1.1 : ℝ) : ℂ)‖ = _
        rw [Complex.norm_real, Real.norm_of_nonneg ht0]
      calc _ ≤ ‖g c b r - H.W r c b‖ + ‖tf' r.1.1‖ * ‖H.W (e0 r) c b - g c b (e0 r)‖ +
            ‖tf r.1.1‖ * ‖H.W (e1 r) c b - g c b (e1 r)‖ := by
            refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) ?_)
            · rw [norm_mul]
            · rw [norm_mul]
        _ ≤ ε + (1 - r.1.1.1) * ε + r.1.1.1 * ε := by
            rw [t1, t2]
            gcongr
        _ = 2 * ε := by ring
    rw [e]
    calc ‖∑ c, H.q r.1.1 a c * _‖ ≤ ∑ c, ‖H.q r.1.1 a c‖ * (2 * ε) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hD c) (norm_nonneg _)
      _ = (∑ c, ‖H.q r.1.1 a c‖) * (2 * ε) := (Finset.sum_mul _ _ _).symm
      _ ≤ |C| * (2 * ε) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have h1 := hC r.1.1 (Set.mem_univ _)
          rw [Real.norm_of_nonneg (by positivity)] at h1
          refine le_trans ?_ (h1.trans (le_abs_self C))
          exact Finset.single_le_sum (f := fun a => ∑ c, ‖H.q r.1.1 a c‖)
            (fun _ _ => by positivity) (Finset.mem_univ a)
      _ < δ := hCε
  let H' : SMap P.cyl ι κ :=
    { q := H.q
      W := ⟨fun r => H.q r.1.1 * D r,
        (H.q.continuous.comp P.cyl.sphereProj.continuous).matrix_mul D.continuous⟩
      q_mul_self := H.q_mul_self
      q_conjTranspose := H.q_conjTranspose
      q_mul_W := fun r => by
        change H.q r.1.1 * (H.q r.1.1 * D r) = H.q r.1.1 * D r
        rw [← Matrix.mul_assoc, H.q_mul_self]
      isUnit := fun r => hnear r _ (hclose r)
      trace_q := H.trace_q }
  -- the approximation has finite order
  choose m hm using fun a b => Proj.tame_of_mem_coordSubalgebra hQ (hg a b)
  set M := Finset.univ.sup fun ab : κ × ι => m ab.1 ab.2
  have hmM : ∀ a b, m a b ≤ M := fun a b =>
    Finset.le_sup (f := fun ab : κ × ι => m ab.1 ab.2) (Finset.mem_univ (a, b))
  have hc := Proj.baseClosed_htame (P := P.comp (ContinuousMap.snd : C(unitInterval × X, X))) M
  have hG : P.cyl.MatHTame M G := fun a b =>
    ⟨g a b, Proj.HTame.mono (hmM a b) (Proj.HTame.of_tame (hm a b)), fun _ => rfl⟩
  have hGe : ∀ t : unitInterval, P.cyl.MatHTame M fun r =>
      G ((P.cyl.sphereMap (unitIncl X t)) (P.sphereMap ContinuousMap.snd r)) := fun t a b =>
    ⟨((g a b).comp (P.cyl.sphereMap (unitIncl X t))).comp (P.sphereMap ContinuousMap.snd),
      Proj.HTame.mono (hmM a b) (Proj.HTame.of_tame
        ((show P.Tame (m a b) _ from (hm a b).comp (unitIncl X t)).comp ContinuousMap.snd)),
      fun _ => rfl⟩
  have hAt : P.cyl.MatHTame M fun r => A.W (P.sphereMap ContinuousMap.snd r) :=
    (((isLin_iff A).1 hA).comp _).matHTame M
  have hBt : P.cyl.MatHTame M fun r => B.W (P.sphereMap ContinuousMap.snd r) :=
    (((isLin_iff B).1 hB).comp _).matHTame M
  have hH' : P.cyl.MatHTame M H'.W :=
    Proj.MatIn.base_mul hc H.q (W₁ := D) (fun _ => rfl)
      (Proj.MatIn.add (W₁ := fun r => G r + tf' r.1.1 •
          (A.W (P.sphereMap ContinuousMap.snd r) - G (e0 r)))
        (W₂ := fun r => tf r.1.1 • (B.W (P.sphereMap ContinuousMap.snd r) - G (e1 r)))
        (fun _ => rfl)
        (Proj.MatIn.add (W₁ := G) (fun _ => rfl) hG
          (Proj.MatIn.base_smul hc tf' (fun _ => rfl)
            (Proj.MatIn.sub (fun _ => rfl) hAt (hGe 0))))
        (Proj.MatIn.base_smul hc tf (fun _ => rfl) (Proj.MatIn.sub (fun _ => rfl) hBt (hGe 1))))
  refine nuLin_eq_of_chain_htame hP M hA hB (Chain.single ⟨hq, H', hH', hHq,
    fun (s : P.sphereBundle) => ?_, fun (s : P.sphereBundle) => ?_⟩)
  · change H.q (0, s.1.1) * (G _ + tf' (0, s.1.1) • (A.W s - G _) +
      tf (0, s.1.1) • (B.W s - G _)) = A.W s
    have e1' : tf' (0, s.1.1) = 1 := by simp [tf']
    have e0' : tf (0, s.1.1) = 0 := by simp [tf]
    rw [e1', e0', one_smul, zero_smul, add_zero,
      show e0 ((P.comp ContinuousMap.snd).sphereMap (unitIncl X 0) s) =
        (P.comp ContinuousMap.snd).sphereMap (unitIncl X 0) s from rfl, add_sub_cancel, hHq]
    exact A.q_mul_W s
  · change H.q (1, s.1.1) * (G _ + tf' (1, s.1.1) • (A.W s - G _) +
      tf (1, s.1.1) • (B.W s - G _)) = B.W s
    have e1' : tf' (1, s.1.1) = 0 := by simp [tf']
    have e0' : tf (1, s.1.1) = 1 := by simp [tf]
    rw [e1', e0', one_smul, zero_smul, add_zero,
      show e1 ((P.comp ContinuousMap.snd).sphereMap (unitIncl X 1) s) =
        (P.comp ContinuousMap.snd).sphereMap (unitIncl X 1) s from rfl, add_sub_cancel, hHq,
        ← hq]
    exact B.q_mul_W s

end Approx

end SMap

end TopComb.KTheory
