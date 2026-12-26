module

public import TopComb.CliffordClasses.Bundles
public import TopComb.CliffordClasses.Products
public import TopComb.CliffordClasses.SphereBundles

/-!
# The class of a Clifford bundle on the sphere bundle

Let `H` be a complex Clifford bundle for the real bundle `ν` over a compact space `B`, with the
grading `Γ` and the multiplication `c`. On `W = S(ν ⊕ ℝ)`, with points `(b, v, s)`, the data
`(π^*H, Γ, c(v), |v|², s)` define the class `σ_H ∈ K(W)`.

* `CliffordBundle.oddFamily`: the data `(g^*H, Γ, c(v), |v|², p)` on a space `X`, for a map
  `g : X → B`, a map `v : X → V` and a function `p`;
* `CliffordBundle.symbol`: the class `σ_H`; it vanishes on the section `s = -1`
  (`pull_south_symbol`), is natural (`symbol_pullback`), and its pullback along `Cap.lift g v p` is
  the class of the data of `g, v, p` (`toK_oddFamily`);
* `CliffordBundle.tensor`: the graded tensor product `H ⊗̂ H'` for `ν ⊕ ν'`;
* `CliffordBundle.TensorIso`: an isomorphism of `H₁ ⊗̂ H₂` with a Clifford bundle `H` for a bundle
  `ν` that is a sum of `ν₁` and `ν₂`, and `TensorIso.toK_mul_toK`: **the product formula**.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped RealInnerProductSpace ComplexOrder Kronecker

namespace TopComb

open KTheory

namespace OddFamily

variable {X ι : Type} [TopologicalSpace X] [Fintype ι] [DecidableEq ι] (F F' : OddFamily X ι)

/-- The class does not change if the operator and the height are multiplied by positive
functions. -/
theorem toK_eq_of_pos [CompactSpace X] (l q : C(X, ℝ)) (hl : ∀ x, 0 < l x) (hq : ∀ x, 0 < q x)
    (hpr : F'.pr = F.pr) (hgr : F'.gr = F.gr) (hop : ∀ x, F'.op x = l x • F.op x)
    (hsq : ∀ x, F'.sq x = l x ^ 2 * F.sq x) (hht : ∀ x, F'.ht x = q x * F.ht x) :
    F'.toK = F.toK := by
  let Z := Extra.zero F
  let p : C(X, ℝ) := ⟨F.ht, F.continuous_ht⟩
  have key (x : X) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
      0 < (a * F.ht x) ^ 2 + b ^ 2 * F.sq x := by
    rcases eq_or_ne (F.ht x) 0 with h | h
    · have := F.pos x
      rw [h, zero_pow two_ne_zero, zero_add] at this
      rw [h, mul_zero, zero_pow two_ne_zero, zero_add]
      positivity
    · have := F.sq_nonneg x
      positivity
  have h' (x) : 0 < (q * p) x ^ 2 + (l x ^ 2 * F.sq x + (0 : C(X, ℝ)) x ^ 2 * Z.sq x) := by
    have := key x (hq x) (hl x)
    change 0 < (q x * F.ht x) ^ 2 + (_ + 0 ^ 2 * 0)
    linarith
  have h₁ : F.toK = (vary Z l 0 (q * p) h').toK := toK_eq_toK_vary Z h' fun t h0 h1 x ↦ by
    have ha : 0 < (1 - t) + t * q x := by
      rcases eq_or_lt_of_le h0 with rfl | h0
      · simp
      · exact add_pos_of_nonneg_of_pos (by linarith) (mul_pos h0 (hq x))
    have hb : 0 < (1 - t) + t * l x := by
      rcases eq_or_lt_of_le h0 with rfl | h0
      · simp
      · exact add_pos_of_nonneg_of_pos (by linarith) (mul_pos h0 (hl x))
    have := key x ha hb
    change 0 < ((1 - t) * F.ht x + t * (q x * F.ht x)) ^ 2 + (_ + (t * 0) ^ 2 * 0)
    calc _ < _ := this
      _ = _ := by ring
  rw [h₁]
  have hP (x) : (F'.pr x) * F'.pr x = F'.pr x := F'.pr_mul_pr x
  refine toK_congr F' _ ⟨F'.pr, F'.continuous_pr⟩ ⟨F'.pr, F'.continuous_pr⟩ hP
    (fun x ↦ (hP x).trans (congrFun hpr x)) (fun x ↦ ?_) (fun x ↦ ?_) (fun x ↦ ?_) fun x ↦ ?_
  · change F'.pr x * F'.gr x = F.gr x * F'.pr x
    rw [F'.pr_mul_gr, ← hgr, F'.gr_mul_pr]
  · change F'.pr x * F'.op x = (l x • F.op x + (0 : ℝ) • 0) * F'.pr x
    rw [F'.pr_mul_op, smul_zero, add_zero, ← hop, F'.op_mul_pr]
  · change l x ^ 2 * F.sq x + 0 ^ 2 * 0 = _
    rw [hsq]
    ring
  · exact (hht x).symm

end OddFamily

namespace CliffordBundle

open ProjectionBundle

variable {B B' V V₁ V₂ : Type} [TopologicalSpace B] [TopologicalSpace B'] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁]
  [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂] {ν : ProjectionBundle B V} {ι ι₁ ι₂ : Type}
  [Fintype ι] [DecidableEq ι] [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
  (H : CliffordBundle ℂ ν ι)

section Data

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (g : C(X, B)) (v : C(X, V))
  (p : C(X, ℝ))

/-- The data `(g^*H, Γ, c(v), |v|², p)` on `X`. -/
def oddFamily (hp : ∀ x, 0 < p x ^ 2 + ‖ν.pr (g x) (v x)‖ ^ 2) : OddFamily X ι where
  pr x := H.pr (g x)
  gr x := H.gr (g x)
  op x := H.cl (g x) (v x)
  sq x := ‖ν.pr (g x) (v x)‖ ^ 2
  ht := p
  continuous_pr := H.continuous_pr.comp g.continuous
  continuous_gr := H.continuous_gr.comp g.continuous
  continuous_op := H.continuous_cl.comp (g.continuous.prodMk v.continuous)
  continuous_sq := ((ν.pr.continuous.comp g.continuous).clm_apply v.continuous).norm.pow 2
  continuous_ht := p.continuous
  gr_mul_gr _ := H.gr_mul_gr _
  pr_mul_gr _ := H.pr_mul_gr _
  gr_mul_pr _ := H.gr_mul_pr _
  pr_mul_op _ := H.pr_mul_cl _ _
  op_mul_pr _ := H.cl_mul_pr _ _
  gr_mul_op _ := H.gr_mul_cl _ _
  op_mul_op _ := H.cl_mul_self _ _
  sq_nonneg _ := sq_nonneg _
  pos := hp

omit [DecidableEq ι] in
theorem cap_pos (z : ν.Cap) : 0 < z.ht ^ 2 + ‖ν.pr z.pt z.fst‖ ^ 2 := by
  rw [z.pr_fst, add_comm, z.norm_sq]
  exact one_pos

/-- The data of a Clifford bundle on the sphere bundle `S(ν ⊕ ℝ)`. -/
def capFamily : OddFamily ν.Cap ι :=
  H.oddFamily (Cap.toBase ν) ⟨Cap.fst, Cap.continuous_fst⟩ ⟨Cap.ht, Cap.continuous_ht⟩ cap_pos

/-- **The class** `σ_H = [(s Γ + c(v))⁺] - [H⁻]` of a Clifford bundle on `S(ν ⊕ ℝ)`. -/
def symbol : K ν.Cap := H.capFamily.toK

variable {g v p}

/-- **The class of the data given by maps `g`, `v`, `p`** is the pullback of the class `σ_H` along
the map `x ↦ (v x, p x) / |(v x, p x)|`. -/
theorem toK_oddFamily [CompactSpace X] (hv : ∀ x, ν.pr (g x) (v x) = v x)
    (hp : ∀ x, 0 < p x ^ 2 + ‖v x‖ ^ 2) (hp' : ∀ x, 0 < p x ^ 2 + ‖ν.pr (g x) (v x)‖ ^ 2) :
    (H.oddFamily g v p hp').toK = pull (Cap.lift g v p hv hp) H.symbol := by
  rw [symbol, ← OddFamily.toK_comp]
  have h (x) : 0 < Cap.len (v x) (p x) := Real.sqrt_pos.2 (by rw [add_comm]; exact hp x)
  let l : C(X, ℝ) := ⟨fun x ↦ (Cap.len (v x) (p x))⁻¹, by
    have h' : Continuous fun x ↦ √(‖v x‖ ^ 2 + p x ^ 2) := by fun_prop
    exact h'.inv₀ fun x ↦ (h x).ne'⟩
  refine (OddFamily.toK_eq_of_pos (H.oddFamily g v p hp')
    (H.capFamily.comp (Cap.lift g v p hv hp)) l l (fun x ↦ inv_pos.2 (h x))
    (fun x ↦ inv_pos.2 (h x)) rfl rfl (fun x ↦ ?_) (fun x ↦ ?_) fun x ↦ ?_).symm
  · exact map_smul (H.cl (g x)) _ _
  · change ‖ν.pr (g x) (l x • v x)‖ ^ 2 = l x ^ 2 * ‖ν.pr (g x) (v x)‖ ^ 2
    rw [map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  · rfl

/-- The class `σ_H` vanishes on the section `s = -1`. -/
theorem pull_south_symbol [CompactSpace B] : pull (Cap.south ν) H.symbol = 0 := by
  rw [symbol, ← OddFamily.toK_comp]
  refine OddFamily.toK_eq_zero_of_ht_neg _ fun b ↦ ?_
  change (Cap.south ν b).ht < 0
  rw [Cap.ht_south]
  norm_num

/-- **Naturality** of the class `σ_H`. -/
theorem symbol_pullback (g : C(B', B)) :
    (H.pullback g).symbol = pull (Cap.pullMap g) H.symbol := by
  rw [symbol, symbol, ← OddFamily.toK_comp]
  rfl

end Data

/-! ### Products -/

/-- The bundle `ν` is the orthogonal sum of the images of `ν₁` and `ν₂` under two linear maps `s₁`,
`s₂`. -/
structure IsSum (ν₁ : ProjectionBundle B V₁) (ν₂ : ProjectionBundle B V₂)
    (ν : ProjectionBundle B V) (s₁ : V₁ →L[ℝ] V) (s₂ : V₂ →L[ℝ] V) : Prop where
  mem : ∀ x v w, ν₁.pr x v = v → ν₂.pr x w = w → ν.pr x (s₁ v + s₂ w) = s₁ v + s₂ w
  norm_sq : ∀ x v w, ν₁.pr x v = v → ν₂.pr x w = w → ‖s₁ v + s₂ w‖ ^ 2 = ‖v‖ ^ 2 + ‖w‖ ^ 2

variable {ν₁ : ProjectionBundle B V₁} {ν₂ : ProjectionBundle B V₂} {s₁ : V₁ →L[ℝ] V}
  {s₂ : V₂ →L[ℝ] V} (H₁ : CliffordBundle ℂ ν₁ ι₁) (H₂ : CliffordBundle ℂ ν₂ ι₂)

/-- An isomorphism of the graded tensor product `H₁ ⊗̂ H₂` with the Clifford bundle `H`, over an
orthogonal decomposition of the bundle `ν`. -/
structure TensorIso (s₁ : V₁ →L[ℝ] V) (s₂ : V₂ →L[ℝ] V) where
  isSum : IsSum ν₁ ν₂ ν s₁ s₂
  /-- The isomorphism `H₁ ⊗ H₂ → H`. -/
  hom : C(B, Matrix ι (ι₁ × ι₂) ℂ)
  /-- The inverse of the isomorphism. -/
  inv : C(B, Matrix (ι₁ × ι₂) ι ℂ)
  inv_mul_hom : ∀ x, inv x * hom x = H₁.pr x ⊗ₖ H₂.pr x
  hom_mul_inv : ∀ x, hom x * inv x = H.pr x
  hom_mul_gr : ∀ x, hom x * (H₁.gr x ⊗ₖ H₂.gr x) = H.gr x * hom x
  hom_mul_cl : ∀ x v w, ν₁.pr x v = v → ν₂.pr x w = w →
    hom x * (H₁.cl x v ⊗ₖ H₂.gr x + H₁.pr x ⊗ₖ H₂.cl x w) = H.cl x (s₁ v + s₂ w) * hom x

variable {H H₁ H₂}

/-- **The product formula.** The product of the classes of the data `(v, p)` for `H₁` and `(w, q)`
for `H₂` is the class of the data `(v + w, min p q)` for `H₁ ⊗̂ H₂`. -/
theorem TensorIso.toK_mul_toK (T : TensorIso H H₁ H₂ s₁ s₂) {X : Type} [TopologicalSpace X]
    [CompactSpace X] {g : C(X, B)} {v : C(X, V₁)} {w : C(X, V₂)} {p q : C(X, ℝ)}
    (hv : ∀ x, ν₁.pr (g x) (v x) = v x) (hw : ∀ x, ν₂.pr (g x) (w x) = w x)
    (hp : ∀ x, 0 < p x ^ 2 + ‖ν₁.pr (g x) (v x)‖ ^ 2)
    (hq : ∀ x, 0 < q x ^ 2 + ‖ν₂.pr (g x) (w x)‖ ^ 2) {vw : C(X, V)}
    (hvw : ∀ x, vw x = s₁ (v x) + s₂ (w x)) {pq : C(X, ℝ)} (hpq : ∀ x, pq x = min (p x) (q x))
    (h : ∀ x, 0 < pq x ^ 2 + ‖ν.pr (g x) (vw x)‖ ^ 2) :
    (H₁.oddFamily g v p hp).toK * (H₂.oddFamily g w q hq).toK = (H.oddFamily g vw pq h).toK := by
  rw [← OddFamily.toK_prod]
  refine OddFamily.toK_congr _ _ (T.hom.comp g) (T.inv.comp g) (fun x ↦ T.inv_mul_hom _)
    (fun x ↦ T.hom_mul_inv _) (fun x ↦ T.hom_mul_gr _) (fun x ↦ ?_) (fun x ↦ ?_) hpq
  · refine (T.hom_mul_cl (g x) _ _ (hv x) (hw x)).trans ?_
    rw [← hvw]
    rfl
  · change ‖ν.pr (g x) (vw x)‖ ^ 2 = ‖ν₁.pr (g x) (v x)‖ ^ 2 + ‖ν₂.pr (g x) (w x)‖ ^ 2
    rw [hvw, T.isSum.mem _ _ _ (hv x) (hw x), T.isSum.norm_sq _ _ _ (hv x) (hw x), hv, hw]

/-- The pullback of an isomorphism `H₁ ⊗̂ H₂ ≅ H`. -/
def TensorIso.pullback (T : TensorIso H H₁ H₂ s₁ s₂) (g : C(B', B)) :
    TensorIso (H.pullback g) (H₁.pullback g) (H₂.pullback g) s₁ s₂ where
  isSum := ⟨fun _ ↦ T.isSum.mem _, fun _ ↦ T.isSum.norm_sq _⟩
  hom := T.hom.comp g
  inv := T.inv.comp g
  inv_mul_hom _ := T.inv_mul_hom _
  hom_mul_inv _ := T.hom_mul_inv _
  hom_mul_gr _ := T.hom_mul_gr _
  hom_mul_cl _ := T.hom_mul_cl _

variable (H₁ H₂)

/-- The multiplication `c₁(v) ⊗ Γ₂ + 1 ⊗ c₂(w)` of the graded tensor product. -/
def tensorCl (x : B) : WithLp 2 (V₁ × V₂) →ₗ[ℝ] Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ :=
  { toFun := fun v ↦ H₁.cl x v.fst ⊗ₖ H₂.gr x + H₁.pr x ⊗ₖ H₂.cl x v.snd
    map_add' := fun v w ↦ by
      change H₁.cl x (v.fst + w.fst) ⊗ₖ _ + _ ⊗ₖ H₂.cl x (v.snd + w.snd) = _
      rw [map_add, map_add, add_kronecker, kronecker_add]
      abel
    map_smul' := fun a v ↦ by
      change H₁.cl x (a • v.fst) ⊗ₖ _ + _ ⊗ₖ H₂.cl x (a • v.snd) = _
      rw [map_smul, map_smul, smul_kronecker, kronecker_smul, RingHom.id_apply, smul_add] }

omit [DecidableEq ι₁] [DecidableEq ι₂] in
theorem tensorCl_apply (x : B) (v : WithLp 2 (V₁ × V₂)) :
    H₁.tensorCl H₂ x v = H₁.cl x v.fst ⊗ₖ H₂.gr x + H₁.pr x ⊗ₖ H₂.cl x v.snd := rfl

/-- **The graded tensor product** `H₁ ⊗̂ H₂`, a Clifford bundle for `ν₁ ⊕ ν₂`, with the
multiplication `c₁(v) ⊗ Γ₂ + 1 ⊗ c₂(w)`. -/
def tensor : CliffordBundle ℂ (ν₁.sum ν₂) (ι₁ × ι₂) where
  pr x := H₁.pr x ⊗ₖ H₂.pr x
  gr x := H₁.gr x ⊗ₖ H₂.gr x
  cl := H₁.tensorCl H₂
  continuous_pr := MvNEquiv.continuous_kronecker H₁.continuous_pr H₂.continuous_pr
  continuous_gr := MvNEquiv.continuous_kronecker H₁.continuous_gr H₂.continuous_gr
  continuous_cl := by
    have h₁ : Continuous fun z : B × WithLp 2 (V₁ × V₂) ↦ z.2.fst :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ V₁ V₂).continuous.fst.comp continuous_snd
    have h₂ : Continuous fun z : B × WithLp 2 (V₁ × V₂) ↦ z.2.snd :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ V₁ V₂).continuous.snd.comp continuous_snd
    exact (MvNEquiv.continuous_kronecker (H₁.continuous_cl.comp (continuous_fst.prodMk h₁))
      (H₂.continuous_gr.comp continuous_fst)).add (MvNEquiv.continuous_kronecker
        (H₁.continuous_pr.comp continuous_fst) (H₂.continuous_cl.comp (continuous_fst.prodMk h₂)))
  pr_conjTranspose x := by rw [conjTranspose_kronecker, H₁.pr_conjTranspose, H₂.pr_conjTranspose]
  gr_conjTranspose x := by rw [conjTranspose_kronecker, H₁.gr_conjTranspose, H₂.gr_conjTranspose]
  cl_conjTranspose x v := by
    rw [tensorCl_apply, conjTranspose_add, conjTranspose_kronecker, conjTranspose_kronecker,
      H₁.cl_conjTranspose, H₂.cl_conjTranspose, H₁.pr_conjTranspose, H₂.gr_conjTranspose]
  pr_mul_pr x := by rw [← mul_kronecker_mul, H₁.pr_mul_pr, H₂.pr_mul_pr]
  gr_mul_gr x := by rw [← mul_kronecker_mul, H₁.gr_mul_gr, H₂.gr_mul_gr]
  pr_mul_gr x := by rw [← mul_kronecker_mul, H₁.pr_mul_gr, H₂.pr_mul_gr]
  pr_mul_cl x v := by
    rw [tensorCl_apply, Matrix.mul_add, ← mul_kronecker_mul, ← mul_kronecker_mul, H₁.pr_mul_cl,
      H₂.pr_mul_gr, H₁.pr_mul_pr, H₂.pr_mul_cl]
  gr_mul_cl x v := by
    rw [tensorCl_apply, Matrix.mul_add, Matrix.add_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
      ← mul_kronecker_mul, ← mul_kronecker_mul, H₁.gr_mul_cl, H₂.gr_mul_cl, H₁.pr_mul_gr,
      H₁.gr_mul_pr, neg_kronecker_eq, OddFamily.kronecker_neg_eq, neg_add]
  cl_mul_self x v := by
    have h : ‖(ν₁.sum ν₂).pr x v‖ ^ 2 = ‖ν₁.pr x v.fst‖ ^ 2 + ‖ν₂.pr x v.snd‖ ^ 2 := by
      rw [ProjectionBundle.sum_pr, WithLp.prod_norm_sq_eq_of_L2]
      rfl
    rw [h, tensorCl_apply, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, ← mul_kronecker_mul,
      ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, H₁.cl_mul_self,
      H₂.cl_mul_self, H₂.gr_mul_gr, H₁.pr_mul_pr, H₁.pr_mul_cl, H₁.cl_mul_pr, H₂.gr_mul_cl,
      OddFamily.kronecker_neg_eq, smul_kronecker, kronecker_smul, add_smul]
    abel

variable (V₁ V₂) in
/-- The inclusion of the first summand. -/
def sumInl : V₁ →L[ℝ] WithLp 2 (V₁ × V₂) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ V₁ V₂).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ V₁ V₂)

variable (V₁ V₂) in
/-- The inclusion of the second summand. -/
def sumInr : V₂ →L[ℝ] WithLp 2 (V₁ × V₂) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ V₁ V₂).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ V₁ V₂)

theorem sumInl_add_sumInr (v : V₁) (w : V₂) :
    sumInl V₁ V₂ v + sumInr V₁ V₂ w = WithLp.toLp 2 (v, w) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ V₁ V₂).injective (Prod.ext (add_zero v) (zero_add w))

theorem isSum_sum (ν₁ : ProjectionBundle B V₁) (ν₂ : ProjectionBundle B V₂) :
    IsSum ν₁ ν₂ (ν₁.sum ν₂) (sumInl V₁ V₂) (sumInr V₁ V₂) where
  mem x v w hv hw := by
    rw [sumInl_add_sumInr, ProjectionBundle.sum_pr]
    exact congrArg (WithLp.toLp 2) (Prod.ext hv hw)
  norm_sq x v w _ _ := by
    rw [sumInl_add_sumInr, WithLp.prod_norm_sq_eq_of_L2]
    rfl

/-- The tensor product as a product over the direct sum. -/
def tensorIso : TensorIso (H₁.tensor H₂) H₁ H₂ (sumInl V₁ V₂) (sumInr V₁ V₂) where
  isSum := isSum_sum ν₁ ν₂
  hom := ⟨_, (H₁.tensor H₂).continuous_pr⟩
  inv := ⟨_, (H₁.tensor H₂).continuous_pr⟩
  inv_mul_hom := (H₁.tensor H₂).pr_mul_pr
  hom_mul_inv := (H₁.tensor H₂).pr_mul_pr
  hom_mul_gr x := ((H₁.tensor H₂).pr_mul_gr x).trans ((H₁.tensor H₂).gr_mul_pr x).symm
  hom_mul_cl x v w _ _ := by
    rw [sumInl_add_sumInr]
    have h := ((H₁.tensor H₂).pr_mul_cl x (WithLp.toLp 2 (v, w))).trans
      ((H₁.tensor H₂).cl_mul_pr x (WithLp.toLp 2 (v, w))).symm
    exact h

end CliffordBundle

end TopComb
