module

public import TopComb.Basic.Defs
public import TopComb.Prescribable.Complex
public import TopComb.PLTop.PolyBasic
public import TopComb.Embedding.MomentCurve
public import TopComb.Index.Products.Hopf

@[expose] public section

/-!
# The PL Haefliger–Weber theorem: statements and reductions

Weber's theorem (C. Weber, Comment. Math. Helv. 42 (1967), 1–27) in the PL category: a finite
simplicial complex `K` of dimension at most `n` has a PL embedding in `ℝ^d` when `3n + 3 ≤ 2d`
and there is a continuous map `Conf₂ |K| → S^{d-1}` that is odd for the swap of the two points.
It is the hard direction of Theorem 3.1 of arXiv:2511.07636 in its simplicial form.

This file states it (`WeberStmt`; it is proved in `TopComb/HW/SBFinal.lean`, `weberStmt`), together
with the statements of the two steps of Weber's proof as Skopenkov presents it (survey
arXiv:math/0604045, §8):

* `NondegAEStmt n d`: an `𝔖₂`-map `Π_2^{(n,n)}(K) → S(W_2^{⊕d})` gives a PL map that is
  injective on every face of `K` and sends disjoint faces to disjoint sets;
* `FKTStmt n d`: such a map can be changed into a PL embedding (A. Skopenkov, Proc. AMS 126
  (1998), after Freedman–Krushkal–Teichner).

It proves:

* `oddSphereMap_of_continuous_injective`, `oddSphereMap_of_plEmbeds`: the easy direction, by the
  normalized difference `(x, y) ↦ (f x - f y) / ‖f x - f y‖`;
* `exists_srMap_PiK_of_oddSphereMap`: the restriction of an odd map on `Conf₂ |K|` to the
  simplicial deleted product, `(x, y) ↦ (v / √2, -v / √2)`;
* `plEmbeds_of_two_mul_add_one_le`: every complex of dimension at most `n` PL embeds in `ℝ^d`
  for `2n + 1 ≤ d`, by the stretched moment curve; this covers `n ≤ 2` in Weber's range;
* `weber_of`: `WeberStmt` from `NondegAEStmt` and `FKTStmt` in the range `n ≥ 3`,
  `3n + 3 ≤ 2d`.

Complexes are `K : Cx N` with `dim K ≤ n` written as `∀ τ ∈ K.faces, τ.card ≤ n + 1`; a PL
embedding is `IsPLOn K f ∧ Set.InjOn f K.space`.
-/

noncomputable section

open Finset

namespace TopComb.HW

/-! ### Statements -/

/-- There is a continuous map `Conf₂ X → S^{d-1}` that is odd for the swap of the two points. -/
def OddSphereMap (X : Type*) [TopologicalSpace X] (d : ℕ) : Prop :=
  ∃ g : C(Conf₂ X, Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1),
    ∀ z, g (Conf₂.swap z) = -g z

/-- `|K|` has a PL embedding in `ℝ^d`. -/
def PLEmbeds {N : ℕ} (K : Cx N) (d : ℕ) : Prop :=
  ∃ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, IsPLOn K f ∧ Set.InjOn f K.space

/-- **Weber's theorem** (PL; Weber 1967, see Skopenkov's survey arXiv:math/0604045): if
`dim K ≤ n`, `3n + 3 ≤ 2d` and there is an odd map `Conf₂ |K| → S^{d-1}`, then `|K|` PL embeds
in `ℝ^d`. -/
def WeberStmt : Prop :=
  ∀ (N n d : ℕ) (K : Cx N), (∀ τ ∈ K.faces, τ.card ≤ n + 1) → 3 * n + 3 ≤ 2 * d →
    OddSphereMap K.space d → PLEmbeds K d

/-- The first step of Weber's proof: an `𝔖₂`-map `Π_2^{(n,n)}(K) → S(W_2^{⊕d})` gives a PL map
that is injective on each face and sends disjoint faces to disjoint sets (a nondegenerate almost
embedding). -/
def NondegAEStmt (n d : ℕ) : Prop :=
  ∀ (N : ℕ) (K : Cx N), (∀ τ ∈ K.faces, τ.card ≤ n + 1) →
    (∃ g, IsSrMap tupAct tupAct (PiK K ![n, n]) (SW 2 d) g) →
    ∃ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, IsPLOn K f ∧
      (∀ σ ∈ K.faces, Set.InjOn f (face σ)) ∧
      ∀ σ ∈ K.faces, ∀ τ ∈ K.faces, Disjoint σ τ → Disjoint (f '' face σ) (f '' face τ)

/-- The second step of Weber's proof: a nondegenerate PL almost embedding can be changed into a
PL embedding (Skopenkov 1998, generalizing Freedman–Krushkal–Teichner, Lemma 5). -/
def FKTStmt (n d : ℕ) : Prop :=
  ∀ (N : ℕ) (K : Cx N), (∀ τ ∈ K.faces, τ.card ≤ n + 1) →
    ∀ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, IsPLOn K f →
      (∀ σ ∈ K.faces, Set.InjOn f (face σ)) →
      (∀ σ ∈ K.faces, ∀ τ ∈ K.faces, Disjoint σ τ → Disjoint (f '' face σ) (f '' face τ)) →
      ∃ f' : (Fin (N + 1) → ℝ) → Fin d → ℝ, IsPLOn K f' ∧ Set.InjOn f' K.space

/-! ### The easy direction -/

/-- A continuous injection `X → ℝ^d` gives an odd map `Conf₂ X → S^{d-1}`, the normalized
difference. -/
theorem oddSphereMap_of_continuous_injective {X : Type*} [TopologicalSpace X] {d : ℕ}
    (f : X → EuclideanSpace ℝ (Fin d)) (hc : Continuous f) (hf : Function.Injective f) :
    OddSphereMap X d := by
  have hne (z : Conf₂ X) : ‖f z.1.1 - f z.1.2‖ ≠ 0 :=
    norm_ne_zero_iff.mpr fun h => z.2 (hf (sub_eq_zero.mp h))
  have hdiff : Continuous fun z : Conf₂ X => f z.1.1 - f z.1.2 :=
    (hc.comp (continuous_fst.comp continuous_subtype_val)).sub
      (hc.comp (continuous_snd.comp continuous_subtype_val))
  refine ⟨⟨fun z => ⟨‖f z.1.1 - f z.1.2‖⁻¹ • (f z.1.1 - f z.1.2), ?_⟩, ?_⟩, fun z => ?_⟩
  · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hne z)]
  · exact ((hdiff.norm.inv₀ hne).smul hdiff).subtype_mk _
  · apply Subtype.ext
    change ‖f z.1.2 - f z.1.1‖⁻¹ • (f z.1.2 - f z.1.1) =
      -(‖f z.1.1 - f z.1.2‖⁻¹ • (f z.1.1 - f z.1.2))
    rw [← neg_sub (f z.1.1), norm_neg, smul_neg]

/-- **The easy direction of Theorem 3.1 of arXiv:2511.07636** (PL form): a PL embedding of `|K|`
in `ℝ^d` gives an odd map `Conf₂ |K| → S^{d-1}`. -/
theorem oddSphereMap_of_plEmbeds {N d : ℕ} {K : Cx N} (h : PLEmbeds K d) :
    OddSphereMap K.space d := by
  obtain ⟨f, hpl, hinj⟩ := h
  refine oddSphereMap_of_continuous_injective (fun x : K.space => WithLp.toLp 2 (f x))
    ((PiLp.continuous_toLp 2 _).comp hpl.isPiecewiseAffineOn.continuousOn.domRestrict) ?_
  intro x y hxy
  exact Subtype.ext (hinj x.2 y.2 (WithLp.toLp_injective 2 hxy))

/-! ### Restriction to the simplicial deleted product -/

/-- A point of `Π_2^e(K)` as a configuration of two distinct points of `|K|`. -/
def pairOf {N : ℕ} {K : Cx N} {e : Fin 2 → ℕ} {x : Fin 2 → Fin (N + 1) → ℝ}
    (hx : x ∈ PiK K e) : Conf₂ K.space :=
  ⟨(⟨x 0, mem_space_of_mem_PiK hx 0⟩, ⟨x 1, mem_space_of_mem_PiK hx 1⟩), fun h => by
    have h' : x 0 = x 1 := congrArg Subtype.val h
    obtain ⟨v, hv⟩ := supp_nonempty_of_mem_Simplex (hx.1.1 0)
    have hd := hx.1.2.1 0 1 (by decide)
    rw [h'] at hd hv
    exact Finset.disjoint_left.mp hd hv hv⟩

theorem tupAct_mem_PiK {N : ℕ} {K : Cx N} {e : Fin 2 → ℕ} {x : Fin 2 → Fin (N + 1) → ℝ}
    (hx : x ∈ PiK K e) (π : Equiv.Perm (Fin 2)) : tupAct π x ∈ PiK K e := by
  refine ⟨⟨fun i => hx.1.1 _, fun i j hij => hx.1.2.1 _ _ fun h => hij (π.symm.injective h),
    ?_⟩, fun i => hx.2 _⟩
  exact Fits.tupAct_left hx.1.2.2 π

/-- The point of `S(W_2^{⊕d})` given by a unit vector `v`: `(v / √2, -v / √2)`. -/
def sw2 {d : ℕ} (v : Fin d → ℝ) : Fin 2 → Fin d → ℝ :=
  fun i => ((-1 : ℝ) ^ (i : ℕ) * (Real.sqrt 2)⁻¹) • v

theorem continuous_sw2 {d : ℕ} : Continuous (sw2 (d := d)) :=
  continuous_pi fun _ => continuous_const_smul _

theorem sw2_mem_SW {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (hv : ‖v‖ = 1) :
    sw2 (WithLp.ofLp v) ∈ SW 2 d := by
  have hs : ∑ j, (WithLp.ofLp v j) ^ 2 = 1 := by
    have h := EuclideanSpace.norm_eq v
    rw [hv] at h
    have h2 := congrArg (· ^ 2) h
    simp only [one_pow, Real.norm_eq_abs, sq_abs] at h2
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h2
    exact h2.symm
  have hc : ((Real.sqrt 2)⁻¹) ^ 2 = (2 : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
  refine ⟨?_, ?_⟩
  · simp [W, sw2, Fin.sum_univ_two]
  · simp only [sw2, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, Fin.val_zero, Fin.val_one,
      pow_zero, pow_one, mul_pow, neg_sq, ← Finset.mul_sum, hs, hc]
    norm_num

theorem sw2_neg {d : ℕ} (v : Fin d → ℝ) : sw2 (-v) = tupAct (Equiv.swap 0 1) (sw2 v) := by
  funext i
  fin_cases i <;> simp [sw2, tupAct]

/-- **Restriction to the simplicial deleted product.** An odd map `Conf₂ |K| → S^{d-1}` gives an
`𝔖₂`-map `Π_2^e(K) → S(W_2^{⊕d})`, `(x, y) ↦ (v / √2, -v / √2)` with `v` the value at `(x, y)`.
-/
theorem exists_srMap_PiK_of_oddSphereMap {N d : ℕ} {K : Cx N} (e : Fin 2 → ℕ)
    (h : OddSphereMap K.space d) :
    ∃ G : (Fin 2 → Fin (N + 1) → ℝ) → Fin 2 → Fin d → ℝ,
      IsSrMap tupAct tupAct (PiK K e) (SW 2 d) G := by
  classical
  obtain ⟨g, hg⟩ := h
  let G : (Fin 2 → Fin (N + 1) → ℝ) → Fin 2 → Fin d → ℝ := fun x =>
    if hx : x ∈ PiK K e then sw2 (WithLp.ofLp (g (pairOf hx) : EuclideanSpace ℝ (Fin d)))
    else 0
  have hG (x : PiK K e) :
      G x = sw2 (WithLp.ofLp (g (pairOf x.2) : EuclideanSpace ℝ (Fin d))) := by
    simp [G, x.2]
  refine ⟨G, ?_, fun x hx => ?_, fun π x hx => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have hpair : Continuous fun x : PiK K e => pairOf x.2 :=
      (((continuous_apply 0).comp continuous_subtype_val).subtype_mk _ |>.prodMk
        (((continuous_apply 1).comp continuous_subtype_val).subtype_mk _)).subtype_mk _
    have : (PiK K e).domRestrict G =
        fun x : PiK K e => sw2 (WithLp.ofLp (g (pairOf x.2) : EuclideanSpace ℝ (Fin d))) :=
      funext hG
    rw [this]
    exact continuous_sw2.comp ((PiLp.continuous_ofLp 2 _).comp
      (continuous_subtype_val.comp (g.continuous.comp hpair)))
  · rw [hG ⟨x, hx⟩]
    exact sw2_mem_SW _ (mem_sphere_zero_iff_norm.mp (g _).2)
  · rw [hG ⟨x, hx⟩, hG ⟨_, tupAct_mem_PiK hx π⟩]
    rcases (by decide : ∀ π : Equiv.Perm (Fin 2), π = 1 ∨ π = Equiv.swap 0 1) π with rfl | rfl
    · have : pairOf (tupAct_mem_PiK hx 1) = pairOf hx := rfl
      rw [this]
      rfl
    · have : pairOf (tupAct_mem_PiK hx (Equiv.swap 0 1)) = Conf₂.swap (pairOf hx) := rfl
      rw [this, hg]
      exact sw2_neg _

/-! ### Small dimensions: the stretched moment curve -/

/-- The linear map with vertex images `p v`. -/
def vertexLinear {N d : ℕ} (p : Fin (N + 1) → Fin d → ℝ) :
    (Fin (N + 1) → ℝ) →ₗ[ℝ] (Fin d → ℝ) where
  toFun := affMap p
  map_add' x y := by simp [affMap, add_smul, Finset.sum_add_distrib]
  map_smul' a x := by simp [affMap, mul_smul, Finset.smul_sum]

/-- Every complex of dimension at most `n` PL embeds in `ℝ^d` for `2n + 1 ≤ d`: the linear map
to the stretched moment curve. -/
theorem plEmbeds_of_two_mul_add_one_le {N n d : ℕ} (K : Cx N)
    (hK : ∀ τ ∈ K.faces, τ.card ≤ n + 1) (hd : 2 * n + 1 ≤ d) : PLEmbeds K d := by
  refine ⟨affMap (stretchedPts d (N + 1)), isPLOn_of_isPiecewiseAffineOn
    (isPiecewiseAffineOn_affineMap (vertexLinear (stretchedPts d (N + 1))).toAffineMap K.space),
    fun x hx y hy hxy => ?_⟩
  have hS : (supp x ∪ supp y).card ≤ d + 1 := by
    have := Finset.card_union_le (supp x) (supp y)
    have := hK _ hx.2.2
    have := hK _ hy.2.2
    omega
  have h := Embedding.momentCurveMap_eq_of_card_le K (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) hS
    (congrArg (WithLp.toLp 2) hxy)
  exact congrArg Subtype.val h

/-! ### The reduction -/

/-- **Weber's theorem from its two steps.** For `n ≤ 2` Weber's range gives
`2n + 1 ≤ d` and the moment curve; for `n ≥ 3` the odd map restricts to the simplicial deleted
product (`exists_srMap_PiK_of_oddSphereMap`), `NondegAEStmt` gives a nondegenerate almost
embedding and `FKTStmt` an embedding. -/
theorem weber_of
    (hND : ∀ n d : ℕ, 3 ≤ n → 3 * n + 3 ≤ 2 * d → NondegAEStmt n d)
    (hFKT : ∀ n d : ℕ, 3 ≤ n → 3 * n + 3 ≤ 2 * d → FKTStmt n d) : WeberStmt := by
  intro N n d K hK hd hΦ
  by_cases hn : 3 ≤ n
  · obtain ⟨f, hpl, hinj, hdisj⟩ :=
      hND n d hn hd N K hK (exists_srMap_PiK_of_oddSphereMap ![n, n] hΦ)
    exact hFKT n d hn hd N K hK f hpl hinj hdisj
  · exact plEmbeds_of_two_mul_add_one_le K hK (by omega)

/-- `WeberStmt` gives both directions of the simplicial Theorem 3.1 of arXiv:2511.07636 in the
range `3n + 3 ≤ 2d`. -/
theorem plEmbeds_iff_oddSphereMap_of_weber (hW : WeberStmt) {N n d : ℕ} (K : Cx N)
    (hK : ∀ τ ∈ K.faces, τ.card ≤ n + 1) (hd : 3 * n + 3 ≤ 2 * d) :
    PLEmbeds K d ↔ OddSphereMap K.space d :=
  ⟨oddSphereMap_of_plEmbeds, hW N n d K hK hd⟩

end TopComb.HW
