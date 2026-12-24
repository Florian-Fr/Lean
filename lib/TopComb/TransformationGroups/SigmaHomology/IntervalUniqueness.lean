module

public import TopComb.TransformationGroups.ComplementaryDimensionSectionUniqueness
public import TopComb.TransformationGroups.HalfTurnExhaust
public import TopComb.TransformationGroups.SpaceOverGluingHomotopy

/-!
# `S^{n-1} × S^{n-1}` is the only `O(n)`-space over `I` with its orbit types

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), Example V.7.4
(p. 263): for `(G, K, H) = (O(n), O(n - 1), O(n - 2))`, `n ≥ 2`, `X = I` and `B = {0, 1}`, there is
just one `G`-space over `X`, the diagonal action of `O(n)` on `S^{n-1} × S^{n-1}`.

* `TopComb.sigmaTorusSpaceOver_equivalent`: every Hausdorff `O(n)`-space over `I` with orbit type
  `O(n - 1)` at the ends and `O(n - 2)` between them is equivalent over `I` to
  `S^{n-1} × S^{n-1}`.

Over each half of `I` the uniqueness over a square gives a cross section with the isotropy groups
of the cross section `s_t = (e₀, cos(πt) e₀ + sin(πt) e₁)` of `S^{n-1} × S^{n-1}`. Over `1/2` the
two differ by an element `R(α) ε` of `O(2)`, and turning the second one by `R(sα) ε`, `0 ≤ s ≤ 1`,
gives a cross section over `I`.
-/

@[expose] public section

noncomputable section

open Set MulAction Matrix unitInterval Topology

open scoped RealInnerProductSpace

namespace TopComb

variable {n : ℕ} (hn : 2 ≤ n)

/-- The cross section of `S^{n-1} × S^{n-1}` over `I`. -/
def intervalSection : C(I, SigmaTorus n) :=
  ⟨fun t => torusSection hn (Real.arccos (1 - 2 * t)),
    (continuous_torusSection hn).comp (Real.continuous_arccos.comp (by fun_prop))⟩

theorem intervalMap_intervalSection (t : I) :
    (sigmaTorusSpaceOver hn).proj (intervalSection hn t) = t :=
  intervalMap_torusSection hn t

/-- **The elements of `O(n)` that preserve the plane of `e₀, e₁`** act on it as `R(α) ε`. -/
theorem exists_frameElt {g : orthogonalGroup (Fin n) ℝ}
    (h : ∀ A ∈ orthogonalStabilizer n 2, g⁻¹ * A * g ∈ orthogonalStabilizer n 2) :
    ∃ α d, (frameElt hn α d)⁻¹ * g ∈ orthogonalStabilizer n 2 := by
  have hfix (v : EuclideanSpace ℝ (Fin n)) (hv : ∀ A ∈ orthogonalStabilizer n 2, A • v = v) :
      ∀ A ∈ orthogonalStabilizer n 2, A • g • v = g • v := fun A hA => by
    have := hv _ (h A hA)
    rwa [mul_smul, mul_smul, inv_smul_eq_iff] at this
  have h₀ := eq_of_forall_orthogonalStabilizer_two hn (hfix (sigmaE0 hn) fun A hA =>
    ((mem_orthogonalStabilizer_two_iff hn).1 hA).1)
  have h₁ := eq_of_forall_orthogonalStabilizer_two hn (hfix (sigmaE1 hn) fun A hA =>
    ((mem_orthogonalStabilizer_two_iff hn).1 hA).2)
  set a := ⟪sigmaE0 hn, g • sigmaE0 hn⟫
  set b := ⟪sigmaE1 hn, g • sigmaE0 hn⟫
  set c := ⟪sigmaE0 hn, g • sigmaE1 hn⟫
  set e := ⟪sigmaE1 hn, g • sigmaE1 hn⟫
  have hab : a ^ 2 + b ^ 2 = 1 := by
    rw [← norm_sq_sigmaE hn, ← h₀, norm_orthogonalGroup_smul, norm_sigmaE0, one_pow]
  have hce : c ^ 2 + e ^ 2 = 1 := by
    rw [← norm_sq_sigmaE hn, ← h₁, norm_orthogonalGroup_smul, norm_sigmaE1, one_pow]
  have hac : a * c + b * e = 0 := by
    have := inner_orthogonalGroup_smul g (sigmaE0 hn) (sigmaE1 hn)
    rw [h₀, h₁, inner_sigmaE0_sigmaE1] at this
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      inner_sigmaE0_self, inner_sigmaE1_self, inner_sigmaE0_sigmaE1, inner_sigmaE1_sigmaE0] at this
    linarith
  obtain ⟨α, hα, hβ⟩ : ∃ α, Real.cos α = a ∧ Real.sin α = b := by
    have hz : (⟨a, b⟩ : ℂ) ≠ 0 := fun h => by
      have h1 : a = 0 := congrArg Complex.re h
      have h2 : b = 0 := congrArg Complex.im h
      rw [h1, h2] at hab
      norm_num at hab
    have hnorm : ‖(⟨a, b⟩ : ℂ)‖ = 1 := by
      rw [Complex.norm_eq_sqrt_sq_add_sq, hab, Real.sqrt_one]
    exact ⟨Complex.arg ⟨a, b⟩, by rw [Complex.cos_arg hz, hnorm, div_one],
      by rw [Complex.sin_arg, hnorm, div_one]⟩
  have hD : (a * e - b * c) ^ 2 = 1 ^ 2 := by
    linear_combination (c ^ 2 + e ^ 2) * hab + hce - (a * c + b * e) * hac
  have hc : c = (a * e - b * c) * -b := by linear_combination a * hac - c * hab
  have he : e = (a * e - b * c) * a := by linear_combination b * hac - e * hab
  obtain ⟨d, hd⟩ : ∃ d, a * e - b * c = boolSign d := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hD with h | h
    · exact ⟨false, by rw [h]; simp [boolSign]⟩
    · exact ⟨true, by rw [h]; simp [boolSign]⟩
  rw [hd] at hc he
  refine ⟨α, d, (mem_orthogonalStabilizer_two_iff hn).2 ⟨?_, ?_⟩⟩
  · rw [mul_smul, inv_smul_eq_iff, frameElt_smul_sigmaE0, hα, hβ, h₀]
  · rw [mul_smul, inv_smul_eq_iff, frameElt_smul_sigmaE1, hα, hβ, h₁, smul_add, smul_smul,
      smul_smul, ← hc, ← he]

theorem continuous_frameElt (d : Bool) : Continuous fun α => frameElt hn α d :=
  (continuous_planeRotation hn).mul continuous_const

/-- Turning the cross section in the plane of `e₀, e₁` does not make its isotropy groups smaller,
except at the ends. -/
theorem stabilizer_intervalSection_le {t : I} {α : ℝ} (d : Bool) (h : t = 1 → α = 0) (ht : t ≠ 0)
    {A : orthogonalGroup (Fin n) ℝ}
    (hA : A ∈ stabilizer (orthogonalGroup (Fin n) ℝ) (intervalSection hn t)) :
    (frameElt hn α d)⁻¹ * A * frameElt hn α d ∈
      stabilizer (orthogonalGroup (Fin n) ℝ) (intervalSection hn t) := by
  suffices h' : A • frameElt hn α d • intervalSection hn t =
      frameElt hn α d • intervalSection hn t by
    rw [mem_stabilizer_iff, mul_smul, mul_smul, h', inv_smul_smul]
  have h₀ : A • sigmaE0 hn = sigmaE0 hn := congrArg SigmaTorus.fst (mem_stabilizer_iff.1 hA)
  by_cases h₁ : t = 1
  · have h₂ : intervalSection hn t = torusSection hn Real.pi := by
      rw [h₁]
      refine congrArg (torusSection hn) ?_
      rw [Icc.coe_one, show (1 : ℝ) - 2 * 1 = -1 by norm_num, Real.arccos_neg_one]
    rw [h₂, h h₁]
    refine SigmaTorus.ext ?_ ?_
    · simp only [SigmaTorus.smul_fst, torusSection_fst, frameElt_smul_sigmaE0, Real.cos_zero,
        Real.sin_zero, one_smul, zero_smul, add_zero, h₀]
    · simp only [SigmaTorus.smul_snd, torusSection_snd, Real.cos_pi, Real.sin_pi, zero_smul,
        add_zero, neg_smul, one_smul, smul_neg, frameElt_smul_sigmaE0, Real.cos_zero,
        Real.sin_zero, h₀]
  · have hs : Real.sin (Real.arccos (1 - 2 * t)) ≠ 0 := by
      have h₂ : (0 : ℝ) < t := unitInterval.pos_iff_ne_zero.2 ht
      have h₃ : (t : ℝ) < 1 := unitInterval.lt_one_iff_ne_one.2 h₁
      rw [Real.sin_arccos]
      exact (Real.sqrt_pos.2 (by nlinarith)).ne'
    have h₂ : A • sigmaE1 hn = sigmaE1 hn := by
      have h₃ : A • (_ • sigmaE0 hn + _ • sigmaE1 hn) = _ • sigmaE0 hn + _ • sigmaE1 hn :=
        congrArg SigmaTorus.snd (mem_stabilizer_iff.1 hA)
      rw [smul_add, smul_comm A, smul_comm A, h₀, add_right_inj] at h₃
      exact smul_right_injective _ hs h₃
    have h₃ (a b : ℝ) : A • (a • sigmaE0 hn + b • sigmaE1 hn) =
        a • sigmaE0 hn + b • sigmaE1 hn := by
      rw [smul_add, smul_comm A, smul_comm A, h₀, h₂]
    refine SigmaTorus.ext ?_ ?_
    · rw [SigmaTorus.smul_fst, SigmaTorus.smul_fst]
      change A • frameElt hn α d • sigmaE0 hn = frameElt hn α d • sigmaE0 hn
      rw [frameElt_smul_sigmaE0, h₃]
    · rw [SigmaTorus.smul_snd, SigmaTorus.smul_snd]
      change A • frameElt hn α d • (_ • sigmaE0 hn + _ • sigmaE1 hn) = frameElt hn α d •
        (_ • sigmaE0 hn + _ • sigmaE1 hn)
      rw [smul_add (frameElt hn α d), smul_comm (frameElt hn α d), smul_comm (frameElt hn α d),
        frameElt_smul_sigmaE0, frameElt_smul_sigmaE1, smul_smul, smul_add _ (_ • sigmaE0 hn),
        smul_smul, smul_smul, smul_add _ (_ • sigmaE0 hn), smul_smul, smul_smul,
        add_add_add_comm, ← add_smul, ← add_smul, h₃]

section Space

attribute [local instance] intervalTrivialAction intervalTrivialAction_continuousConstSMul

/-- The action on `W × I`, trivial on `I`, is continuous. -/
theorem continuousSMul_prod_interval {G W : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace W] [MulAction G W] [ContinuousSMul G W] : ContinuousSMul G (W × I) :=
  ⟨(continuous_fst.smul (continuous_fst.comp continuous_snd)).prodMk
    (continuous_snd.comp continuous_snd)⟩

/-- An equivariant homeomorphism `Z × I ≅ W × I` carries a map `b : I → Z` to a map `I → W` with
the same isotropy groups. -/
theorem exists_map_of_prod_interval {G Z W : Type*} [Group G] [TopologicalSpace Z]
    [TopologicalSpace W] [MulAction G Z] [MulAction G W]
    (θ : EquivariantHomeomorph G (Z × I) (W × I)) (b : C(I, Z)) :
    ∃ q : C(I, W), (∀ t, q t = (θ (b t, 0)).1) ∧ ∀ t, stabilizer G (q t) = stabilizer G (b t) := by
  have hb : Continuous fun t => (b t, (0 : I)) := by fun_prop
  refine ⟨⟨fun t => (θ (b t, 0)).1, continuous_fst.comp (θ.continuous.comp hb)⟩, fun _ => rfl,
    fun t => ?_⟩
  ext g
  have h : g • θ (b t, 0) = θ (b t, 0) ↔ g • (b t, (0 : I)) = (b t, 0) := by
    rw [← θ.map_smul]
    exact θ.toHomeomorph.injective.eq_iff
  exact ⟨fun h' => congrArg Prod.fst (h.1 (Prod.ext h' rfl)),
    fun h' => congrArg Prod.fst (h.2 (Prod.ext h' rfl))⟩

variable {W : Type*} [TopologicalSpace W] [T2Space W] [MulAction (orthogonalGroup (Fin n) ℝ) W]
  [ContinuousSMul (orthogonalGroup (Fin n) ℝ) W] (s : SpaceOver (intervalOrbitStructure n) W)

/-- **Cross sections over a half of `I`**, with the isotropy groups of the cross section of
`S^{n-1} × S^{n-1}`. -/
theorem exists_section_half {j : I → I} (hj : IsEmbedding j) (h₀ : j 0 = 0 ∨ j 0 = 1)
    (h₁ : ∀ t, t ≠ 0 → j t ≠ 0 ∧ j t ≠ 1) :
    ∃ q : C(I, W), (∀ t, s.proj (q t) = j t) ∧ ∀ t, stabilizer (orthogonalGroup (Fin n) ℝ) (q t) =
      stabilizer (orthogonalGroup (Fin n) ℝ) (intervalSection hn (j t)) := by
  have := continuousSMul_prod_interval (G := orthogonalGroup (Fin n) ℝ)
    (W := (sigmaTorusSpaceOver hn).part (range j))
  have := continuousSMul_prod_interval (G := orthogonalGroup (Fin n) ℝ) (W := s.part (range j))
  obtain ⟨θ, hθ⟩ := spaceOverSquare_equivalent hn
    (κ := prodStructure fun t => intervalOrbitStructure n (j t))
    (fun _ => ite_eq_left h₀) (fun z hz => ite_eq_right (not_or.2 (h₁ z.1 hz)))
    ((sigmaTorusSpaceOver hn).restrictAlong hj).prodI (s.restrictAlong hj).prodI
  have hm (t : I) : intervalSection hn (j t) ∈ (sigmaTorusSpaceOver hn).part (range j) :=
    ⟨t, (intervalMap_intervalSection hn _).symm⟩
  let b : C(I, (sigmaTorusSpaceOver hn).part (range j)) :=
    ⟨fun t => ⟨_, hm t⟩, ((intervalSection hn).continuous.comp hj.continuous).subtype_mk _⟩
  obtain ⟨q, hq, hqs⟩ := exists_map_of_prod_interval θ b
  refine ⟨⟨fun t => (q t : W), continuous_subtype_val.comp q.continuous⟩, fun t => ?_, fun t => ?_⟩
  · have h' : (s.restrictAlong hj).proj (q t) = t := by
      rw [hq]
      exact (congrArg Prod.fst (hθ (b t, 0))).trans
        ((sigmaTorusSpaceOver hn).restrictAlong_proj_eq hj (intervalMap_intervalSection hn _).symm)
    exact (s.apply_restrictAlong_proj hj _).symm.trans (congrArg j h')
  · exact (SubMulAction.stabilizer_of_subMul _).symm.trans ((hqs t).trans
      (SubMulAction.stabilizer_of_subMul _))

include hn in
/-- **Example V.7.4, the `O(n)`-spaces over `I`** (Bredon, *Introduction to Compact Transformation
Groups*, Example V.7.4, p. 263). For `n ≥ 2`, every Hausdorff `O(n)`-space over `I = [0, 1]` with
orbit type `O(n)/O(n - 1)` over `0` and `1` and `O(n)/O(n - 2)` over the interior is equivalent
over `I` to `S^{n-1} × S^{n-1}` with the diagonal action. -/
theorem sigmaTorusSpaceOver_equivalent : (sigmaTorusSpaceOver hn).Equivalent s := by
  -- the cross sections `q₀` over `[0, 1/2]` and `q₁` over `[1/2, 1]`
  let j₀ : I → I := fun t => ⟨t / 2, by linarith [t.2.1], by linarith [t.2.2]⟩
  let j₁ : I → I := fun t => ⟨1 - t / 2, by linarith [t.2.2], by linarith [t.2.1]⟩
  have hj₀ : IsEmbedding j₀ := by
    have hc : Continuous j₀ := by fun_prop
    refine (hc.isClosedEmbedding fun a b h => Subtype.ext ?_).isEmbedding
    have h' : (a : ℝ) / 2 = b / 2 := congrArg Subtype.val h
    linarith
  have hj₁ : IsEmbedding j₁ := by
    have hc : Continuous j₁ := by fun_prop
    refine (hc.isClosedEmbedding fun a b h => Subtype.ext ?_).isEmbedding
    have h' : 1 - (a : ℝ) / 2 = 1 - b / 2 := congrArg Subtype.val h
    linarith
  have hpos (t : I) (ht : t ≠ 0) : (0 : ℝ) < t := unitInterval.pos_iff_ne_zero.2 ht
  obtain ⟨q₀, hq₀, hqs₀⟩ := exists_section_half hn s hj₀ (.inl (Subtype.ext (zero_div _)))
    fun t ht => ⟨fun h => by
      have h' : (t : ℝ) / 2 = 0 := congrArg Subtype.val h
      linarith [hpos t ht], fun h => by
      have h' : (t : ℝ) / 2 = 1 := congrArg Subtype.val h
      linarith [t.2.2]⟩
  obtain ⟨q₁, hq₁, hqs₁⟩ := exists_section_half hn s hj₁
    (.inr (Subtype.ext (by change 1 - (0 : ℝ) / 2 = 1; norm_num)))
    fun t ht => ⟨fun h => by
      have h' : 1 - (t : ℝ) / 2 = 0 := congrArg Subtype.val h
      linarith [t.2.2], fun h => by
      have h' : 1 - (t : ℝ) / 2 = 1 := congrArg Subtype.val h
      linarith [hpos t ht]⟩
  -- they differ by `R(α) ε` over `1/2`
  have hj : j₀ 1 = j₁ 1 := Subtype.ext (by change (1 : ℝ) / 2 = 1 - 1 / 2; norm_num)
  have hsec : intervalSection hn (j₁ 1) = torusSection hn (Real.pi / 2) := by
    refine congrArg (torusSection hn) ?_
    change Real.arccos (1 - 2 * (1 - 1 / 2)) = _
    rw [show (1 : ℝ) - 2 * (1 - 1 / 2) = 0 by norm_num, Real.arccos_zero]
  have hstab (A : orthogonalGroup (Fin n) ℝ) : A • q₁ 1 = q₁ 1 ↔ A ∈ orthogonalStabilizer n 2 := by
    rw [← mem_stabilizer_iff, hqs₁, hsec, mem_stabilizer_iff, mem_orthogonalStabilizer_two_iff hn]
    refine ⟨fun h => ⟨congrArg SigmaTorus.fst h, ?_⟩, fun h => SigmaTorus.ext h.1 ?_⟩
    · have h' := congrArg SigmaTorus.snd h
      simpa only [SigmaTorus.smul_snd, torusSection_snd, Real.cos_pi_div_two,
        Real.sin_pi_div_two, zero_smul, one_smul, zero_add] using h'
    · simpa only [SigmaTorus.smul_snd, torusSection_snd, Real.cos_pi_div_two,
        Real.sin_pi_div_two, zero_smul, one_smul, zero_add] using h.2
  obtain ⟨g, hg⟩ : ∃ g : orthogonalGroup (Fin n) ℝ, g • q₁ 1 = q₀ 1 :=
    orbitRel_apply.1 (Quotient.exact (s.homeo.injective ((hq₀ 1).trans (hj ▸ (hq₁ 1).symm))))
  obtain ⟨α, d, hαd⟩ := exists_frameElt hn (g := g) fun A hA => (hstab _).1 (by
    have h : A • q₀ 1 = q₀ 1 := by
      rw [← mem_stabilizer_iff, hqs₀, hj, ← hqs₁, mem_stabilizer_iff]
      exact (hstab A).2 hA
    rw [mul_smul, mul_smul, hg, h, ← hg, inv_smul_smul])
  have hαq : frameElt hn α d • q₁ 1 = q₀ 1 := by
    rw [← hg, ← (hstab _).2 hαd, smul_smul, smul_smul, ← mul_assoc, mul_inv_cancel, one_mul,
      mul_smul, (hstab _).2 hαd]
  -- the cross section over `I`
  let a : I → I := fun t => ⟨min (2 * t) 1, le_min (by linarith [t.2.1]) zero_le_one,
    min_le_right _ _⟩
  let b : I → I := fun t => ⟨min (2 - 2 * t) 1, le_min (by linarith [t.2.2]) zero_le_one,
    min_le_right _ _⟩
  have ha (t : I) (ht : (t : ℝ) ≤ 1 / 2) : j₀ (a t) = t := Subtype.ext (by
    change min (2 * (t : ℝ)) 1 / 2 = t
    rw [min_eq_left (by linarith)]
    ring)
  have hb (t : I) (ht : 1 / 2 ≤ (t : ℝ)) : j₁ (b t) = t := Subtype.ext (by
    change 1 - min (2 - 2 * (t : ℝ)) 1 / 2 = t
    rw [min_eq_left (by linarith)]
    ring)
  let r : C(I, W) := ⟨fun t => if (t : ℝ) ≤ 1 / 2 then q₀ (a t) else
      frameElt hn (α * b t) d • q₁ (b t), by
    have ca : Continuous a := by fun_prop
    have cb : Continuous b := by fun_prop
    refine Continuous.if_le (q₀.continuous.comp ca)
      (((continuous_frameElt hn d).comp (by fun_prop)).smul (q₁.continuous.comp cb))
      continuous_subtype_val continuous_const fun t ht => ?_
    have h₁ : a t = 1 := Subtype.ext (by change min (2 * (t : ℝ)) 1 = 1; rw [ht]; norm_num)
    have h₂ : b t = 1 := Subtype.ext (by change min (2 - 2 * (t : ℝ)) 1 = 1; rw [ht]; norm_num)
    rw [h₁, h₂, Icc.coe_one, mul_one, hαq]⟩
  have hr (t : I) : s.proj (r t) = t := by
    change s.proj (if (t : ℝ) ≤ 1 / 2 then _ else _) = t
    split_ifs with h
    · rw [hq₀, ha t h]
    · rw [s.proj_smul, hq₁, hb t (not_le.1 h).le]
  have hrs (t : I) : stabilizer (orthogonalGroup (Fin n) ℝ) (intervalSection hn t) ≤
      stabilizer (orthogonalGroup (Fin n) ℝ) (r t) := by
    intro A hA
    change A ∈ stabilizer _ (if (t : ℝ) ≤ 1 / 2 then _ else _)
    split_ifs with h
    · rwa [hqs₀, ha t h]
    · have h' := not_le.1 h
      have h₁ := stabilizer_intervalSection_le hn (t := t) (α := α * b t) d (fun ht => by
        have : (b t : ℝ) = 0 := by
          change min (2 - 2 * (t : ℝ)) 1 = 0
          rw [ht]
          norm_num
        rw [this, mul_zero]) (fun ht => by
          rw [ht, Icc.coe_zero] at h'
          norm_num at h') hA
      have h₂ : (frameElt hn (α * b t) d)⁻¹ * A * frameElt hn (α * b t) d ∈
          stabilizer (orthogonalGroup (Fin n) ℝ) (q₁ (b t)) := by
        rwa [hqs₁, hb t h'.le]
      rw [mem_stabilizer_iff, mul_smul, mul_smul, inv_smul_eq_iff] at h₂
      exact h₂
  -- the equivalence
  let e := (sigmaTorusSpaceOver hn).homeo
  obtain ⟨F, hF, hFp, -⟩ := exists_equivariant_of_sections
    ((e.trans s.homeo.symm : _ ≃ₜ _) : C(_, _)) ((intervalSection hn).comp (e : C(_, _)))
    (fun q => e.injective (intervalMap_intervalSection hn (e q))) (r.comp (s.homeo : C(_, _)))
    (fun q => s.homeo.injective (hr (s.homeo q))) fun q => by
      change stabilizer _ (intervalSection hn (e q)) ≤ stabilizer _ (r (s.homeo (s.homeo.symm _)))
      rw [s.homeo.apply_symm_apply]
      exact hrs _
  have hFp' (x : SigmaTorus n) : s.proj (F x) = (sigmaTorusSpaceOver hn).proj x :=
    (congrArg s.homeo (hFp x)).trans (s.homeo.apply_symm_apply _)
  obtain ⟨θ, hθ⟩ := SpaceOver.exists_equivariantHomeomorph_of_map (sigmaTorusSpaceOver hn) s
    ⟨F, hF⟩ hFp'
  exact ⟨θ, fun x => (congrArg s.proj (congrFun hθ x)).trans (hFp' x)⟩

end Space

end TopComb
