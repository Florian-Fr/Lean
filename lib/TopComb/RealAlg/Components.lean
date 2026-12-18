module

public import TopComb.RealAlg.PolyDeriv
public import TopComb.RealAlg.Corner
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Analysis.Calculus.FDeriv.Prod

@[expose] public section

/-!
# Components of the complement of real hypersurfaces in generic position

Let `g_j`, `j : κ`, be real polynomials of degree at most `k ≥ 1` in the variables `σ`
(`m = |σ|`), let `δ : κ → ℝ` and `a : σ → ℝ`, and let `W` be the set of points where
`g_j ≠ δ_j` for all `j`. If the data are generic (`Generic`: `a ≠ 0`, the values `δ_S` are regular
values of `(g_j)_{j ∈ S}`, and `(a, δ_S)` is a regular value of the Lagrange map of
`(g_j)_{j ∈ S}`), then a set of points of `W` in distinct components with compact closures has
at most `(2k)^m ∑_{|S| ≤ m} 4^{|S|}` elements (`card_le_of_generic`).

For each point `p`, the linear function `ℓ = ⟨a, ·⟩` attains its maximum on the closure of the
component of `p` at a point `y`; `S` is the set of `j` with `g_j(y) = δ_j`, so `|S| ≤ m`. A
corner chart at `y` (`exists_corner`) shows that the component is the one meeting `y` with the
signs of `p` on `S`, and Lagrange multipliers (`exists_lagrange`) make `(y, λ)` a nondegenerate
zero of the Lagrange system, a square system of weighted degrees `< 2k` and `< 2` in the
variables `x` (weight `1`) and `λ` (weight `k`), with at most `2^{|S|} (2k)^m` such zeros
(`card_le_prod_of_nondegenerate`).
-/

noncomputable section

open MvPolynomial Finsupp Set Filter Topology Function

namespace TopComb.RealAlg

variable {σ κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]

/-- The polynomials `g_j`, `j ∈ S`. -/
def restrictFamily (g : κ → MvPolynomial σ ℝ) (S : Finset κ) : S → MvPolynomial σ ℝ :=
  fun j => g j

/-- The Lagrange system of `(g_j)_{j ∈ S}` in the variables `x : σ` and `λ : S`: the components
`∑_j λ_j ∂g_j/∂x_l` and `g_j`. -/
def lagrange (g : κ → MvPolynomial σ ℝ) (S : Finset κ) :
    σ ⊕ S → MvPolynomial (σ ⊕ S) ℝ
  | .inl l => ∑ j : S, X (.inr j) * rename Sum.inl (pderiv l (g j))
  | .inr j => rename Sum.inl (g j)

/-- The value `(a, δ_S)` of the Lagrange map. -/
def lagrangeValue (a : σ → ℝ) (δ : κ → ℝ) (S : Finset κ) : σ ⊕ S → ℝ :=
  Sum.elim a fun j => δ j

/-- The complement of the hypersurfaces `g_j = δ_j`. -/
def complementSet (g : κ → MvPolynomial σ ℝ) (δ : κ → ℝ) : Set (σ → ℝ) :=
  {x | ∀ j, eval x (g j) ≠ δ j}

/-- Generic data: `a ≠ 0`, every `δ_S` is a regular value of `(g_j)_{j ∈ S}`, and every
`(a, δ_S)` is a regular value of the Lagrange map. -/
structure Generic (g : κ → MvPolynomial σ ℝ) (δ : κ → ℝ) (a : σ → ℝ) : Prop where
  ne_zero : a ≠ 0
  reg_restrict : ∀ (S : Finset κ) (x : σ → ℝ), (∀ j : S, eval x (g j) = δ j) →
    Surjective (fderiv ℝ (polyMap (restrictFamily g S)) x)
  reg_lagrange : ∀ (S : Finset κ) (z : σ ⊕ S → ℝ), polyMap (lagrange g S) z = lagrangeValue a δ S →
    Surjective (fderiv ℝ (polyMap (lagrange g S)) z)

/-- The linear function `x ↦ ∑ a_l x_l`. -/
def linFun (a : σ → ℝ) : (σ → ℝ) →L[ℝ] ℝ := ∑ l, a l • ContinuousLinearMap.proj l

theorem linFun_single (a : σ → ℝ) (l : σ) : linFun a (Pi.single l 1) = a l := by
  simp only [linFun, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [Finset.sum_eq_single l] <;> simp +contextual

omit [Fintype σ] [DecidableEq σ] [DecidableEq κ] in
theorem isOpen_complementSet (g : κ → MvPolynomial σ ℝ) (δ : κ → ℝ) :
    IsOpen (complementSet g δ) := by
  have : complementSet g δ = ⋂ j, {x | eval x (g j) ≠ δ j} := by ext; simp [complementSet]
  rw [this]
  exact isOpen_iInter_of_finite fun j => isOpen_ne_fun (MvPolynomial.continuous_eval _)
    continuous_const

omit [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ] in
/-- On a component of `W`, each `g_j - δ_j` keeps its sign. -/
theorem mul_pos_of_mem_component {g : κ → MvPolynomial σ ℝ} {δ : κ → ℝ} {p x : σ → ℝ}
    (hx : x ∈ connectedComponentIn (complementSet g δ) p) (j : κ) :
    0 < (eval p (g j) - δ j) * (eval x (g j) - δ j) := by
  set C := connectedComponentIn (complementSet g δ) p
  have hp : p ∈ C := mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨x, hx⟩)
  have hCW : C ⊆ complementSet g δ := connectedComponentIn_subset _ _
  set h : (σ → ℝ) → ℝ := fun z => eval z (g j) - δ j
  have hh : Continuous h := (MvPolynomial.continuous_eval _).sub continuous_const
  have hne : ∀ z ∈ C, h z ≠ 0 := fun z hz => sub_ne_zero.mpr (hCW hz j)
  have hpre : IsPreconnected C := isPreconnected_connectedComponentIn
  by_contra hneg
  push Not at hneg
  have h0 : (0 : ℝ) ∈ h '' C := by
    rcases le_or_gt (h p) 0 with hp0 | hp0
    · have hx0 : 0 ≤ h x := by
        by_contra hx0; push Not at hx0
        have := hne p hp; have := hne x hx; nlinarith [mul_pos_of_neg_of_neg
          (lt_of_le_of_ne hp0 (hne p hp)) hx0]
      exact hpre.intermediate_value hp hx hh.continuousOn ⟨hp0, hx0⟩
    · have hx0 : h x ≤ 0 := by
        by_contra hx0; push Not at hx0; nlinarith [mul_pos hp0 hx0]
      exact hpre.intermediate_value hx hp hh.continuousOn ⟨hx0, hp0.le⟩
  obtain ⟨z, hz, hz0⟩ := h0
  exact hne z hz hz0

theorem fderiv_polyMap_apply {τ ι : Type*} [Fintype τ] [Fintype ι] (F : ι → MvPolynomial τ ℝ)
    (y v : τ → ℝ) (j : ι) :
    fderiv ℝ (polyMap F) y v j = fderiv ℝ (fun x => eval x (F j)) y v := by
  have hd : ∀ i, DifferentiableAt ℝ (fun x : τ → ℝ => eval x (F i)) y := fun i =>
    ((AnalyticOnNhd.eval_mvPolynomial (F i)).contDiff (n := 1)).differentiable one_ne_zero y
  have : polyMap F = fun x i => eval x (F i) := rfl
  rw [this, fderiv_pi hd]
  rfl

omit [Fintype σ] [Fintype κ] [DecidableEq κ] in
/-- The weighted degree bounds of the Lagrange system. -/
theorem weightLT_lagrange {g : κ → MvPolynomial σ ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hg : ∀ j, (g j).totalDegree ≤ k) (S : Finset κ) (c : σ ⊕ S → ℝ) (v : σ ⊕ S) :
    WeightLT (Sum.elim (fun _ => 1) fun _ => k)
      (Sum.elim (fun _ => 1) (fun _ => k) v * Sum.elim (fun _ => 2 * k) (fun _ => 2) v)
      (lagrange g S v - C (c v)) := by
  rcases v with l | j
  · simp only [lagrange, Sum.elim_inl, one_mul]
    refine WeightLT.sub (WeightLT.sum fun j _ => ?_) (weightLT_C (by omega) _)
    have h := (WeightLT.rename (w := Sum.elim (fun _ => 1) fun _ => k) (N := k)
      Sum.inl_injective (p := pderiv l (g j)) ?_).X_mul (Sum.inr j)
    · simpa [two_mul] using h
    · intro ν hν
      have := degree_add_one_le_of_mem_support_pderiv hν
      have hw : weight ((Sum.elim (fun _ : σ => 1) fun _ : S => k) ∘ Sum.inl : σ → ℕ) ν =
          ν.degree := by
        rw [degree_eq_weight_one]; rfl
      have := hg j
      omega
  · simp only [lagrange, Sum.elim_inr]
    refine WeightLT.sub ?_ (weightLT_C (by omega) _)
    refine WeightLT.rename Sum.inl_injective ((weightLT_one_of_totalDegree (hg j)).mono ?_)
    omega

theorem mul_pos_trans {a b c : ℝ} (h1 : 0 < a * b) (h2 : 0 < b * c) : 0 < a * c := by
  have hb : b ≠ 0 := by rintro rfl; simp at h1
  have hbb : 0 < b * b := mul_self_pos.mpr hb
  by_contra h
  push Not at h
  nlinarith [mul_pos h1 h2, mul_nonpos_of_nonpos_of_nonneg h hbb.le]

/-- **Components in generic position.** For generic data, points of `W` in distinct components
with compact closures number at most `(2k)^m ∑_{|S| ≤ m} 4^{|S|}`. -/
theorem card_le_of_generic {g : κ → MvPolynomial σ ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hg : ∀ j, (g j).totalDegree ≤ k) {δ : κ → ℝ} {a : σ → ℝ} (hgen : Generic g δ a)
    (P : Finset (σ → ℝ)) (hPW : ∀ p ∈ P, p ∈ complementSet g δ)
    (hPsep : ∀ p ∈ P, ∀ p' ∈ P, p' ∈ connectedComponentIn (complementSet g δ) p → p = p')
    (hPbdd : ∀ p ∈ P, IsCompact (closure (connectedComponentIn (complementSet g δ) p))) :
    P.card ≤ ∑ S ∈ (Finset.univ : Finset (Finset κ)).filter (fun S => S.card ≤ Fintype.card σ),
      4 ^ S.card * (2 * k) ^ Fintype.card σ := by
  classical
  set W := complementSet g δ with hWdef
  set Cp : (σ → ℝ) → Set (σ → ℝ) := fun p => connectedComponentIn W p
  have hpC : ∀ p ∈ P, p ∈ Cp p := fun p hp => mem_connectedComponentIn (hPW p hp)
  -- maximum points of `ℓ` on the closures of the components
  have hy : ∀ p ∈ P, ∃ y ∈ closure (Cp p), IsMaxOn (linFun a) (closure (Cp p)) y :=
    fun p hp => (hPbdd p hp).exists_isMaxOn ⟨p, subset_closure (hpC p hp)⟩
      (linFun a).continuous.continuousOn
  choose! y hyC hymax using hy
  set Sp : (σ → ℝ) → Finset κ := fun p => Finset.univ.filter fun j => eval (y p) (g j) = δ j
  have hSp : ∀ p, ∀ j : Sp p, eval (y p) (g j) = δ j := fun p j => (Finset.mem_filter.mp j.2).2
  set hf : (σ → ℝ) → κ → ℝ := fun x j => eval x (g j) - δ j
  have hfp : ∀ p ∈ P, ∀ j, hf p j ≠ 0 := fun p hp j => sub_ne_zero.mpr (hPW p hp j)
  set G : (S : Finset κ) → (σ → ℝ) → S → ℝ := fun S => polyMap (restrictFamily g S)
  have hGy : ∀ p x (j : Sp p), (G (Sp p) x - G (Sp p) (y p)) j = hf x j := by
    intro p x j; simp [G, polyMap, restrictFamily, hf, hSp p j]
  -- corner data at `y p`
  have corner : ∀ p, ∃ V ∈ 𝓝 (y p), ∀ T : Set (Sp p → ℝ), Convex ℝ T →
      ∃ Q ⊆ {x | ∀ j ∉ Sp p, eval x (g j) ≠ δ j}, IsPreconnected Q ∧
        (∀ x ∈ Q, G (Sp p) x - G (Sp p) (y p) ∈ T) ∧
        ∀ x ∈ V, G (Sp p) x - G (Sp p) (y p) ∈ T → x ∈ Q := by
    intro p
    refine exists_corner (hasStrictFDerivAt_polyMap _ _) (hgen.reg_restrict _ _ (hSp p)) ?_
    have hU : {x : σ → ℝ | ∀ j ∉ Sp p, eval x (g j) ≠ δ j} =
        ⋂ j ∈ (Sp p)ᶜ, {x | eval x (g j) ≠ δ j} := by ext; simp
    refine (hU ▸ isOpen_biInter_finset fun j _ =>
      isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const).mem_nhds ?_
    intro j hj; simpa [Sp] using hj
  choose V hV Qf hQfU hQfpre hQfT hQfV using corner
  set T : (p : σ → ℝ) → Set (Sp p → ℝ) := fun p => {c | ∀ j : Sp p, 0 < hf p j * c j}
  have hTconv : ∀ p, Convex ℝ (T p) := by
    intro p
    have : T p = ⋂ j : Sp p, {c : Sp p → ℝ | 0 < hf p j * c j} := by ext; simp [T]
    rw [this]
    refine convex_iInter fun j => ?_
    have := (convex_Ioi (0 : ℝ)).linear_preimage
      ((hf p j) • (LinearMap.proj (R := ℝ) (φ := fun _ : Sp p => ℝ) j))
    simpa [Set.preimage, smul_eq_mul] using this
  set Q : (p : σ → ℝ) → Set (σ → ℝ) := fun p => Qf p (T p) (hTconv p)
  -- (A) the corner of `p` lies in the component of every `p'` with the same signs
  have hA : ∀ p ∈ P, ∀ p' ∈ P, y p' = y p → (∀ j ∈ Sp p, 0 < hf p j * hf p' j) →
      Q p ⊆ Cp p' ∧ (Q p ∩ Cp p').Nonempty := by
    intro p hp p' hp' hyy hsgn
    obtain ⟨z, hzV, hzC⟩ := mem_closure_iff_nhds.mp (hyy ▸ hyC p' hp') (V p) (hV p)
    have hzT : G (Sp p) z - G (Sp p) (y p) ∈ T p := by
      intro j
      rw [hGy]
      exact mul_pos_trans (hsgn j j.2) (mul_pos_of_mem_component hzC j)
    have hzQ : z ∈ Q p := hQfV p (T p) (hTconv p) z hzV hzT
    have hQW : Q p ⊆ W := by
      intro x hx j
      by_cases hj : j ∈ Sp p
      · have h1 := hQfT p (T p) (hTconv p) x hx
        have := h1 ⟨j, hj⟩
        rw [hGy] at this
        intro hx0
        simp [hf, hx0] at this
      · exact hQfU p (T p) (hTconv p) hx j hj
    have hsub := (hQfpre p (T p) (hTconv p)).subset_connectedComponentIn hzQ hQW
    rw [← connectedComponentIn_eq hzC] at hsub
    exact ⟨hsub, z, hzQ, hzC⟩
  -- (B) at most `m` active polynomials
  have hB : ∀ p, (Sp p).card ≤ Fintype.card σ := by
    intro p
    have h := LinearMap.finrank_le_finrank_of_surjective
      (f := (fderiv ℝ (G (Sp p)) (y p)).toLinearMap) (hgen.reg_restrict _ _ (hSp p))
    simpa using h
  -- (C) Lagrange multipliers
  have hC : ∀ S : Finset κ, ∀ p ∈ P, Sp p = S → ∃ lam : S → ℝ,
      polyMap (lagrange g S) (Sum.elim (y p) lam) = lagrangeValue a δ S := by
    intro S p hp hS
    subst hS
    have hTopen : IsOpen (T p) := by
      have : T p = ⋂ j : Sp p, {c : Sp p → ℝ | 0 < hf p j * c j} := by ext; simp [T]
      rw [this]
      exact isOpen_iInter_of_finite fun j =>
        isOpen_lt continuous_const (continuous_const.mul (continuous_apply j))
    have hTcone : ∀ c ∈ T p, ∀ t : ℝ, 0 < t → t • c ∈ T p := by
      intro c hc t ht j
      have := hc j
      simp only [Pi.smul_apply, smul_eq_mul]
      nlinarith
    have hs₀ : (fun j : Sp p => hf p j) ∈ T p := fun j => mul_self_pos.mpr (hfp p hp j)
    obtain ⟨μ, hμ⟩ := exists_lagrange (hasStrictFDerivAt_polyMap _ (y p)).hasFDerivAt
      (hgen.reg_restrict _ _ (hSp p)) hTopen hTcone hs₀ (hV p) fun x hxV hxT =>
        hymax p hp (subset_closure ((hA p hp p hp rfl fun j _ =>
          mul_self_pos.mpr (hfp p hp j)).1 (hQfV p (T p) (hTconv p) x hxV hxT)))
    refine ⟨fun j => μ (Pi.single j 1), ?_⟩
    ext v
    rcases v with l | j
    · have h1 := hμ (Pi.single l 1)
      rw [linFun_single] at h1
      have h2 := LinearMap.pi_apply_eq_sum_univ μ.toLinearMap
        (fderiv ℝ (polyMap (restrictFamily g (Sp p))) (y p) (Pi.single l 1))
      simp only [ContinuousLinearMap.coe_coe] at h2
      rw [h2] at h1
      simp only [lagrange, polyMap, lagrangeValue, Sum.elim_inl, map_sum, map_mul, eval_X,
        Sum.elim_inr, eval_rename, Sum.elim_comp_inl]
      rw [h1]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [fderiv_polyMap_apply, show (fun x => eval x (restrictFamily g (Sp p) j)) =
        fun x => eval x (g j) from rfl, fderiv_eval_single]
      have hs : (fun i : Sp p => if j = i then (1 : ℝ) else 0) = Pi.single j 1 := by
        ext i; simp [Pi.single_apply, eq_comm]
      simp only [hs, smul_eq_mul]
      ring
    · simp only [lagrange, polyMap, lagrangeValue, Sum.elim_inr, eval_rename, Sum.elim_comp_inl]
      exact hSp p j
  -- (D) the count for a fixed active set
  have hD : ∀ S : Finset κ, (P.filter fun p => Sp p = S).card ≤
      4 ^ S.card * (2 * k) ^ Fintype.card σ := by
    intro S
    set PS := P.filter fun p => Sp p = S
    have hC' : ∀ p ∈ PS, ∃ lam : S → ℝ,
        polyMap (lagrange g S) (Sum.elim (y p) lam) = lagrangeValue a δ S :=
      fun p hp => hC S p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2
    choose! lam hlam using hC'
    set Z := PS.image fun p => Sum.elim (y p) (lam p)
    set F : σ ⊕ S → MvPolynomial (σ ⊕ S) ℝ := fun v => lagrange g S v - C (lagrangeValue a δ S v)
    have hFmap : polyMap F = fun z => polyMap (lagrange g S) z - lagrangeValue a δ S := by
      ext z v; simp [F, polyMap]
    have hZ : Z.card ≤ ∏ v : σ ⊕ S, Sum.elim (fun _ => 2 * k) (fun _ => 2) v := by
      refine card_le_prod_of_nondegenerate (Sum.elim (fun _ => 1) fun _ => k) _ F
        (fun v => weightLT_lagrange hk hg S _ v) Z fun z hz => ?_
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
      refine ⟨by rw [hFmap]; simp [hlam p hp], ?_⟩
      rw [hFmap, fderiv_sub_const]
      exact hgen.reg_lagrange S _ (hlam p hp)
    have hprod : ∏ v : σ ⊕ S, Sum.elim (fun _ => 2 * k) (fun _ => 2) v =
        (2 * k) ^ Fintype.card σ * 2 ^ S.card := by
      rw [Fintype.prod_sum_type]; simp
    have hY : (PS.image y).card ≤ Z.card := by
      have : PS.image y = Z.image fun z => z ∘ Sum.inl := by
        rw [Finset.image_image]; rfl
      rw [this]; exact Finset.card_image_le
    set φ : (σ → ℝ) → (σ → ℝ) × (S → Bool) := fun p => (y p, fun j => decide (0 < hf p j))
    have hinj : Set.InjOn φ PS := by
      intro p hp p' hp' hpp
      have hp1 := Finset.mem_filter.mp hp
      have hp1' := Finset.mem_filter.mp hp'
      have hyy : y p' = y p := (congrArg Prod.fst hpp).symm
      have hsgn : ∀ j ∈ Sp p, 0 < hf p j * hf p' j := by
        intro j hj
        have hj' : j ∈ S := hp1.2 ▸ hj
        have := congrFun (congrArg Prod.snd hpp) ⟨j, hj'⟩
        simp only [φ, decide_eq_decide] at this
        rcases lt_or_gt_of_ne (hfp p hp1.1 j) with h | h
        · have h' : hf p' j < 0 := by
            rcases lt_or_gt_of_ne (hfp p' hp1'.1 j) with h' | h'
            · exact h'
            · exact absurd (this.mpr h') (not_lt.mpr h.le)
          exact mul_pos_of_neg_of_neg h h'
        · exact mul_pos h (this.mp h)
      obtain ⟨hsub, z, hzQ, hzC'⟩ := hA p hp1.1 p' hp1'.1 hyy hsgn
      have hzC := (hA p hp1.1 p hp1.1 rfl fun j _ => mul_self_pos.mpr (hfp p hp1.1 j)).1 hzQ
      have : p' ∈ Cp p := by
        have e1 : Cp p = connectedComponentIn W z := connectedComponentIn_eq hzC
        have e2 : Cp p' = connectedComponentIn W z := connectedComponentIn_eq hzC'
        rw [e1, ← e2]; exact hpC p' hp1'.1
      exact hPsep p hp1.1 p' hp1'.1 this
    calc PS.card = (PS.image φ).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ ((PS.image y) ×ˢ (Finset.univ : Finset (S → Bool))).card := by
          refine Finset.card_le_card fun q hq => ?_
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
          exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_univ _⟩
      _ = (PS.image y).card * 2 ^ S.card := by simp
      _ ≤ (2 * k) ^ Fintype.card σ * 2 ^ S.card * 2 ^ S.card := by
          gcongr; exact hY.trans (hZ.trans hprod.le)
      _ = 4 ^ S.card * (2 * k) ^ Fintype.card σ := by
          rw [show (4 : ℕ) ^ S.card = 2 ^ S.card * 2 ^ S.card by rw [← mul_pow]; norm_num]; ring
  -- (E) sum over the active sets
  rw [Finset.card_eq_sum_card_fiberwise (f := Sp)
    (t := (Finset.univ : Finset (Finset κ)).filter fun S => S.card ≤ Fintype.card σ)
    fun p _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB p⟩]
  exact Finset.sum_le_sum fun S _ => hD S

end TopComb.RealAlg
