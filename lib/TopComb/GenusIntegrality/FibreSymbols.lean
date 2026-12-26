module

public import TopComb.CliffordClasses.SplitClasses
public import TopComb.KTheory.Bott

/-!
# The class of a Clifford module is not a proper multiple

Let `E` be a complex vector space of dimension `m`, let `H` be a complex Clifford module of
dimension `2ᵐ` for the underlying real vector space, and let `σ_H ∈ K(S(E ⊕ ℝ))` be its class. If
`σ_H = c β` with an integer `c`, then `c = ± 1`. For the proof one splits off complex lines and
obtains a map `(S²)ᵐ → S(E ⊕ ℝ)` such that the pullback of `σ_H` is, up to the sign, the product of
the Bott classes of the factors, and applies the product form of Bott periodicity.

* `TopComb.KTheory.IsPrimitive`: elements of `K(Z)` that are only trivial multiples;
* `TopComb.KTheory.IsPrimitive.mul_bottK`: the products with the Bott class of `S²`;
* `TopComb.CliffordBundle.exists_pull_lineModule_eq`: the class `[P] - 1` of a line bundle `P ⊆ ℂ²`
  is a pullback of the class of `Λ(L)`;
* `TopComb.CliffordBundle.exists_isPrimitive_pull`: the result on `(S²)ᵐ`;
* `TopComb.CliffordBundle.isPrimitive_symbol`: **the class `σ_H` is not a proper multiple**.
-/

@[expose] public section

noncomputable section

open Matrix Module Topology

attribute [local instance] InnerProductSpace.complexToReal

namespace TopComb

namespace KTheory

/-- The elements of `K(Z)` that are only trivial multiples of elements. -/
def IsPrimitive {Z : Type} [TopologicalSpace Z] (b : K Z) : Prop :=
  ∀ (c : ℤ) (y : K Z), b = c • y → c = 1 ∨ c = -1

/-- The product of a primitive element with the Bott class `[H] - 1` of `S²`. -/
theorem IsPrimitive.mul_bottK {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    {b : K Z} (hb : IsPrimitive b) : IsPrimitive (pull (sphereFst Z) b * (bottK Z - 1)) := by
  intro c y hy
  obtain ⟨⟨y₀, y₁⟩, rfl⟩ := (bottSplitHom_bijective Z).2 y
  have h : bottSplitHom Z (0, b) = bottSplitHom Z (c • (y₀, y₁)) := by
    rw [map_zsmul, ← hy, bottSplitHom_apply, map_zero, zero_add]
  exact hb c y₁ (congrArg Prod.snd ((bottSplitHom_bijective Z).1 h))

/-- An element of rank `± 1` is primitive. -/
theorem isPrimitive_of_rankAt {Z : Type} [TopologicalSpace Z] {b : K Z} (z : Z)
    (hb : K.rankAt z b = 1 ∨ K.rankAt z b = -1) : IsPrimitive b := by
  rintro c y rfl
  rw [map_zsmul, smul_eq_mul] at hb
  refine Int.isUnit_iff.1 (isUnit_of_dvd_unit (Dvd.intro _ rfl) (Int.isUnit_iff.2 hb))

/-- The rank of the class of a self-adjoint idempotent family is the trace. -/
theorem IdemFamily.rankAt_toK {Z ι : Type} [TopologicalSpace Z] [Fintype ι] [DecidableEq ι]
    (e : IdemFamily Z ι) (he : ∀ z, (e z)ᴴ = e z) (z : Z) :
    ((K.rankAt z e.toK : ℤ) : ℂ) = (e z).trace := by
  rw [e.toK_eq_of_selfAdjoint he _ (Proj.mvnEquiv_ofReindex (Fintype.equivFin ι) (fun z ↦ e z)
    e.continuous e.mul_self he), K.rankAt_toK, Int.cast_natCast,
    ← trace_eq_rank (Proj.mul_self _ _),
    Proj.ofReindex_apply, trace_reindex]

end KTheory

namespace CliffordBundle

open KTheory ProjectionBundle

/-! ### Complex lines -/

section Line

variable {Z V κ : Type} [TopologicalSpace Z] [CompactSpace Z] [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] [Fintype κ] [DecidableEq κ] (b : OrthonormalBasis κ ℂ V)
  {L : ComplexProjectionBundle PUnit V} (hL : L.HasRank 1)

/-- **The class of a line bundle in `ℂ²`**: for a self-adjoint idempotent family `P` of matrices of
size two and trace one, `[P] - 1` is a pullback of the class of the Clifford module `Λ(L)`. -/
theorem exists_pull_lineModule_eq (P : IdemFamily Z (Unit ⊕ Unit)) (hP : ∀ z, (P z)ᴴ = P z)
    (hP' : ∀ z, (P z).trace = 1) : ∃ g : C(Z, L.realify.Cap),
      pull g (lineModule b L hL).symbol = P.toK - 1 := by
  obtain ⟨e, he, hLe⟩ := hL.exists_unit PUnit.unit
  let a (z : Z) : ℂ := P z (.inl ()) (.inl ())
  let β (z : Z) : ℂ := P z (.inr ()) (.inl ())
  have hβ (z) : P z (.inl ()) (.inr ()) = star (β z) := (congrFun (congrFun (hP z) _) _).symm
  have ha (z) : star (a z) = a z := congrFun (congrFun (hP z) (.inl ())) (.inl ())
  have ha' (z) : ((a z).re : ℂ) = a z := Complex.conj_eq_iff_re.1 (ha z)
  have hd (z) : P z (.inr ()) (.inr ()) = 1 - a z := by
    have h := hP' z
    rw [trace, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_unique] at h
    exact eq_sub_of_add_eq' h
  have hP₀ (z) : P z = fromBlocks (a z • 1) (star (β z) • 1) (β z • 1) ((1 - a z) • 1) := by
    ext (i | i) (j | j)
    · exact (mul_one _).symm
    · exact (hβ z).trans (mul_one _).symm
    · exact (mul_one _).symm
    · exact (hd z).trans (mul_one _).symm
  have hn (z) : a z * a z + star (β z) * β z = a z := by
    have h := congrFun (congrFun (P.mul_self z) (.inl ())) (.inl ())
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_unique] at h
    refine Eq.trans ?_ h
    rw [← hβ]
  have hac : Continuous a := P.continuous.matrix_elem _ _
  have hβc : Continuous β := P.continuous.matrix_elem _ _
  let v : C(Z, V) := ⟨fun z ↦ (2 * β z) • e, by fun_prop⟩
  let p : C(Z, ℝ) := ⟨fun z ↦ 2 * (a z).re - 1, by fun_prop⟩
  have hv (z) : L.realify.pr PUnit.unit (v z) = v z := by
    change L.pr PUnit.unit ((2 * β z) • e) = (2 * β z) • e
    rw [hLe, inner_smul_right, inner_self_eq_norm_sq_to_K, he]
    simp
  have hvn (z) : p z ^ 2 + ‖v z‖ ^ 2 = 1 := by
    have h₁ : ‖v z‖ ^ 2 = 4 * ‖β z‖ ^ 2 := by
      change ‖(2 * β z) • e‖ ^ 2 = _
      rw [norm_smul, he, mul_one, norm_mul, mul_pow, Complex.norm_ofNat]
      norm_num
    have h₂ : (a z).re * (a z).re + ‖β z‖ ^ 2 = (a z).re := by
      have h := hn z
      have h₃ : star (β z) * β z = ((‖β z‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_pow]
        exact Complex.conj_mul' _
      rw [h₃, ← ha' z] at h
      exact_mod_cast h
    rw [h₁]
    change (2 * (a z).re - 1) ^ 2 + _ = 1
    linear_combination 4 * h₂
  have hp (z) : 0 < p z ^ 2 + ‖v z‖ ^ 2 := by rw [hvn]; exact one_pos
  have hp' (z) :
      0 < p z ^ 2 + ‖L.realify.pr ((.const Z PUnit.unit : C(Z, PUnit)) z) (v z)‖ ^ 2 := by
    change 0 < p z ^ 2 + ‖L.realify.pr PUnit.unit (v z)‖ ^ 2
    rw [hv]
    exact hp z
  refine ⟨Cap.lift (.const Z PUnit.unit) v p hv hp, ?_⟩
  rw [← (lineModule b L hL).toK_oddFamily hv hp hp']
  let F := (lineModule b L hL).oddFamily (.const Z PUnit.unit) v p hp'
  let c := colMat b e
  have hc : cᴴ * c = 1 := by
    rw [conjTranspose_colMat_mul, inner_self_eq_norm_sq_to_K, he]
    simp
  have hN : prMat b L PUnit.unit = c * cᴴ := prMat_eq_of_unit b hLe
  have hl (z) : F.len z = 1 := by
    change √(p z ^ 2 + ‖L.realify.pr PUnit.unit (v z)‖ ^ 2) = 1
    rw [hv, hvn, Real.sqrt_one]
  -- the projection onto the positive part
  have h₁ : P.toK = F.plus.toK := by
    let W : Matrix (Unit ⊕ κ) (Unit ⊕ Unit) ℂ := fromBlocks 1 0 0 c
    have hW : Wᴴ * W = 1 := by
      rw [fromBlocks_conjTranspose, fromBlocks_multiply, hc]
      simp
    have hplus (z) : F.plus z = W * P z * Wᴴ := by
      rw [OddFamily.plus_apply, OddFamily.inv, hl, inv_one, one_smul]
      change (2⁻¹ : ℝ) • (fromBlocks 1 0 0 (prMat b L PUnit.unit) +
        (p z • fromBlocks 1 0 0 (-prMat b L PUnit.unit) +
          fromBlocks 0 (colMat b (L.pr PUnit.unit (v z)))ᴴ
            (colMat b (L.pr PUnit.unit (v z))) 0)) = _
      have h₂ : colMat b (L.pr PUnit.unit (v z)) = (2 * β z) • c := by
        rw [show L.pr PUnit.unit (v z) = v z from hv z]
        exact map_smul _ _ _
      have h₃ (M : Matrix (Unit ⊕ κ) (Unit ⊕ κ) ℂ) (t : ℝ) : t • M = (t : ℂ) • M :=
        (Complex.coe_smul t M).symm
      have h₄ : (p z : ℂ) = 2 * a z - 1 := by
        change ((2 * (a z).re - 1 : ℝ) : ℂ) = _
        rw [← ha' z]
        push_cast
        rfl
      rw [h₂, hN, hP₀, fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply, h₃, h₃,
        h₄, fromBlocks_smul, fromBlocks_add, fromBlocks_add, fromBlocks_smul]
      simp only [conjTranspose_smul, conjTranspose_one, conjTranspose_zero, Matrix.mul_zero,
        Matrix.mul_one, Matrix.one_mul, add_zero, zero_add, smul_zero, Matrix.mul_smul,
        Matrix.smul_mul]
      congr 1
      · rw [smul_add, smul_smul]
        ext i j
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        push_cast
        ring
      · rw [smul_smul]
        congr 1
        rw [star_mul']
        push_cast
        simp
      · rw [smul_smul]
        congr 1
        push_cast
        ring
      · ext i j
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
        push_cast
        ring
    refine IdemFamily.Equivalent.toK_eq ⟨⟨fun z ↦ W * P z, continuous_const.matrix_mul
      P.continuous⟩, ⟨fun z ↦ P z * Wᴴ, P.continuous.matrix_mul continuous_const⟩,
        fun z ↦ ⟨?_, ?_⟩⟩
    · change W * P z * (P z * Wᴴ) = F.plus z
      rw [hplus, ← Matrix.mul_assoc, Matrix.mul_assoc W, P.mul_self]
    · change P z * Wᴴ * (W * P z) = P z
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, hW, Matrix.one_mul, P.mul_self]
  -- the odd part
  have h₂ : (1 : K Z) = F.minus.toK := by
    have h : (IdemFamily.one Z Unit).toK = 1 := by
      rw [IdemFamily.toK_one, Fintype.card_unit, Nat.cast_one]
    rw [← h]
    let W : Matrix (Unit ⊕ κ) Unit ℂ := fromRows 0 c
    refine IdemFamily.Equivalent.toK_eq ⟨.const Z W, .const Z Wᴴ, fun z ↦ ⟨?_, ?_⟩⟩
    · change W * Wᴴ = (2⁻¹ : ℝ) • (fromBlocks 1 0 0 (prMat b L PUnit.unit) +
        -fromBlocks 1 0 0 (-prMat b L PUnit.unit))
      rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromRows_mul_fromCols, hN,
        fromBlocks_neg, fromBlocks_add, fromBlocks_smul]
      congr 1
      · simp
      · simp
      · simp
      · rw [neg_neg, ← two_smul ℝ, smul_smul]
        norm_num
    · change Wᴴ * W = 1
      rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows, hc]
      simp
  rw [h₁, h₂]
  rfl

/-- The Bott class of the sphere `S²` is a pullback of the class of the Clifford module `Λ(L)`. -/
theorem exists_pull_lineModule_eq_bottK :
    ∃ g : C(Unit × Sphere2, L.realify.Cap),
      pull g (lineModule b L hL).symbol = bottK Unit - 1 := by
  refine exists_pull_lineModule_eq b hL _ bottClutch_idem_conjTranspose fun q ↦ ?_
  obtain ⟨p, rfl⟩ := suspMap_surjective q
  rw [ClutchPath.idem_suspMap, ClutchPath.cyl_apply, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    inv_mul_of_det_ne_zero ((bottClutch Unit).det_ne_zero p), Matrix.one_mul]
  change (fromBlocks (1 : Matrix Unit Unit ℂ) 0 0 0).trace = 1
  rw [trace_fromBlocks_zero, trace_one, trace_zero]
  simp

end Line

/-! ### Splitting off lines -/

section Split

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- A Clifford module of dimension one for the zero bundle. -/
theorem isPrimitive_of_trace_eq_one {ι : Type} [Fintype ι] [DecidableEq ι]
    {ν : ProjectionBundle PUnit V} (H : CliffordBundle ℂ ν ι) (ht : (H.pr PUnit.unit).trace = 1) :
    ∃ g : C(PUnit, ν.Cap), IsPrimitive (pull g H.symbol) := by
  let p : C(PUnit, ℝ) := .const _ 1
  have hv (x : PUnit) :
      ν.pr (ContinuousMap.id PUnit x) ((0 : C(PUnit, V)) x) = (0 : C(PUnit, V)) x :=
    map_zero _
  have hp (x : PUnit) : 0 < p x ^ 2 + ‖(0 : C(PUnit, V)) x‖ ^ 2 := by
    change 0 < (1 : ℝ) ^ 2 + _
    positivity
  have hp' (x : PUnit) :
      0 < p x ^ 2 + ‖ν.pr (ContinuousMap.id PUnit x) ((0 : C(PUnit, V)) x)‖ ^ 2 := by
    rw [hv]
    exact hp x
  refine ⟨Cap.lift (.id _) 0 p hv hp, ?_⟩
  rw [← H.toK_oddFamily hv hp hp']
  let F := H.oddFamily (.id PUnit) 0 p hp'
  have hF : F.toK = F.neg.minus.toK - F.minus.toK := F.toK_of_ht_pos fun _ ↦ one_pos
  have h₁ : K.rankAt PUnit.unit F.neg.minus.toK + K.rankAt PUnit.unit F.minus.toK = 1 := by
    rw [← map_add, F.toK_minus_add]
    have h := F.bundle.rankAt_toK (fun x ↦ H.pr_conjTranspose x) PUnit.unit
    rw [show (F.bundle PUnit.unit).trace = 1 from ht] at h
    exact_mod_cast h
  obtain ⟨n₁, h₂⟩ : ∃ n : ℕ, K.rankAt PUnit.unit F.neg.minus.toK = n := ⟨_, K.rankAt_toK _ _⟩
  obtain ⟨n₂, h₃⟩ : ∃ n : ℕ, K.rankAt PUnit.unit F.minus.toK = n := ⟨_, K.rankAt_toK _ _⟩
  refine isPrimitive_of_rankAt PUnit.unit ?_
  rw [hF, map_sub]
  omega

/-- The line spanned by a unit vector. -/
def spanBundle (e : V) (he : ‖e‖ = 1) : ComplexProjectionBundle PUnit V where
  pr := .const _ ((innerSL ℂ e).smulRight e)
  idem _ v := by
    change inner ℂ e (inner ℂ e v • e) • e = inner ℂ e v • e
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K, he]
    simp
  symm _ v w := by
    change inner ℂ (inner ℂ e v • e) w = inner ℂ v (inner ℂ e w • e)
    rw [inner_smul_left, inner_smul_right, inner_conj_symm, mul_comm]

theorem hasRank_spanBundle (e : V) (he : ‖e‖ = 1) : (spanBundle e he).HasRank 1 := fun x ↦ by
  have h : (spanBundle e he).fiber x = Submodule.span ℂ {e} := by
    refine le_antisymm (fun v hv ↦ ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
    · rw [← show inner ℂ e v • e = v from (spanBundle e he).mem_fiber.1 hv]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self e)
    · refine (spanBundle e he).mem_fiber.2 ?_
      change inner ℂ e e • e = e
      rw [inner_self_eq_norm_sq_to_K, he]
      simp
  rw [h]
  exact finrank_span_singleton (norm_ne_zero_iff.1 (by rw [he]; exact one_ne_zero))

/-- **The pullback of the class of a Clifford module to a product of spheres `S²`** is primitive. -/
theorem exists_isPrimitive_pull [FiniteDimensional ℂ V] {ι : Type} [Fintype ι] [DecidableEq ι]
    {m : ℕ} {E : ComplexProjectionBundle PUnit V} (hE : E.HasRank m)
    (H : CliffordBundle ℂ E.realify ι) (ht : (H.pr PUnit.unit).trace = 2 ^ m) :
    ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : CompactSpace Z) (_ : T2Space Z)
      (g : C(Z, E.realify.Cap)), IsPrimitive (pull g H.symbol) := by
  induction m generalizing E with
  | zero =>
    obtain ⟨g, hg⟩ := H.isPrimitive_of_trace_eq_one (by rw [ht, pow_zero])
    exact ⟨PUnit, inferInstance, inferInstance, inferInstance, g, hg⟩
  | succ m ih =>
    have : FiniteDimensional ℝ V := .complexToReal V
    let b := stdOrthonormalBasis ℂ V
    obtain ⟨⟨e, heE⟩, he⟩ : ∃ e : E.fiber PUnit.unit, ‖e‖ = 1 := by
      have : Nontrivial (E.fiber PUnit.unit) := nontrivial_of_finrank_pos (R := ℂ) (by
        rw [hE]
        exact m.succ_pos)
      exact exists_norm_eq _ zero_le_one
    let L := spanBundle e he
    have hL : L.HasRank 1 := hasRank_spanBundle e he
    have h₀ (x) : L.fiber x ≤ E.fiber x := fun v hv ↦ by
      rw [← show inner ℂ e v • e = v from L.mem_fiber.1 hv]
      exact Submodule.smul_mem _ _ heE
    have hE' : (E.diff L h₀).HasRank m :=
      ComplexProjectionBundle.HasRank.diff (by rwa [add_comm]) hL h₀
    obtain ⟨Z, _, _, _, g, hg⟩ := ih hE' (H.splitOff b hL h₀) (by
      have h₁ := trace_splitOff (H := H) (b := b) hL h₀ PUnit.unit
      rw [ht, pow_succ'] at h₁
      exact mul_left_cancel₀ two_ne_zero h₁.symm)
    obtain ⟨k, hk⟩ := exists_pull_lineModule_eq_bottK b hL
    have T := splitIso (H := H) (b := b) hL h₀
    let ν₁ := (E.diff L h₀).realify
    have hk' : Continuous fun q : Z × Sphere2 ↦ k ((), q.2) :=
      k.continuous.comp (continuous_const.prodMk continuous_snd)
    let G : C(Z × Sphere2, Double ν₁ L.realify) :=
      ⟨fun q ↦ .of (g q.1) (k ((), q.2)).vec (k ((), q.2)).vec_mem (k ((), q.2)).norm_vec,
        Sph.continuous_iff.2 ⟨g.continuous.comp continuous_fst,
          show Continuous fun q : Z × Sphere2 ↦ (k ((), q.2)).vec from
            Sph.continuous_vec.comp hk'⟩⟩
    refine ⟨Z × Sphere2, inferInstance, inferInstance, inferInstance, T.isSum.join.comp G, ?_⟩
    have h₁ : (fstCap ν₁ L.realify).comp G = g.comp (sphereFst Z) := rfl
    have h₂ : (sndCap ν₁ L.realify).comp G =
        k.comp ⟨fun q : Z × Sphere2 ↦ ((), q.2), by fun_prop⟩ := rfl
    rw [pull_comp, RingHom.comp_apply, T.pull_join_symbol, map_mul, ← RingHom.comp_apply,
      ← pull_comp, ← RingHom.comp_apply, ← pull_comp, h₁, h₂, pull_comp, pull_comp,
      RingHom.comp_apply, RingHom.comp_apply, hk, map_sub, map_one, ← bottK_eq_pull]
    exact hg.mul_bottK

/-- **The class of a Clifford module of dimension `2ᵐ`** is not a proper multiple. -/
theorem isPrimitive_symbol [FiniteDimensional ℂ V] {ι : Type} [Fintype ι] [DecidableEq ι]
    {m : ℕ} {E : ComplexProjectionBundle PUnit V} (hE : E.HasRank m)
    (H : CliffordBundle ℂ E.realify ι) (ht : (H.pr PUnit.unit).trace = 2 ^ m) :
    IsPrimitive H.symbol := by
  obtain ⟨Z, _, _, _, g, hg⟩ := H.exists_isPrimitive_pull hE ht
  rintro c y h
  exact hg c (pull g y) (by rw [h, map_zsmul])

end Split

end CliffordBundle

end TopComb
