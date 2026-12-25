module

public import TopComb.TransformationGroups.HomotopySphereInvolutions.Tube
public import TopComb.TransformationGroups.HomotopySphereInvolutions.FixedSets
public import TopComb.TransformationGroups.SphereInvolutions.TubeInsertion

/-!
# Invariant tubes with product ends

The statements of the first part of `TopComb.TransformationGroups.SphereInvolutions.TubeInsertion`
on tubes in `Sⁿ × ℝ`, for closed manifolds `M` with the mod `2` cohomology of `Sⁿ`.

* `TopComb.SmoothInvolution.IsTube`: invariant tubes with product ends in a cylinder; for `M = Sⁿ`
  this is `TopComb.SphereInvolution.IsTube`;
* `TopComb.SmoothInvolution.Cylinder.exists_isTube`: they exist; for `M = Sⁿ` this is
  `TopComb.SphereInvolution.Cylinder.exists_isTube`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric Module

open scoped Manifold ContDiff

namespace TopComb.SmoothInvolution

variable {n k j : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Euc n) M]
  [IsManifold (𝓡 n) ∞ M]

omit [IsManifold (𝓡 n) ∞ M] in
/-- **Frames at a product end.** -/
theorem mfderiv_consFrame_of_end {D : Euc n × ℝ → M × ℝ} {e : Euc n → M} {v : Euc n}
    {s c : ℝ} (he : MDifferentiableAt (𝓡 n) (𝓡 n) e v)
    (h : ∀ᶠ p in 𝓝 (v, s), D p = (e p.1, p.2 + c)) (b : Fin j → Euc n) :
    (fun i => (mfderiv (modelQ n) (modelQ n) D (v, s) (consFrame (0, 1) b i) : Euc n × ℝ)) =
      consFrame (0, 1) fun i => (mfderiv (𝓡 n) (𝓡 n) e v (b i) : Euc n) := by
  funext i
  have h1 : D =ᶠ[𝓝 (v, s)] Prod.map e fun t => t + c := h
  rw [h1.mfderiv_eq]
  refine (mfderiv_prodMap_line he ((hasDerivAt_id s).add_const c) _).trans ?_
  refine Fin.cases ?_ (fun i => ?_) i
  · exact Prod.ext (map_zero _) (one_mul 1)
  · exact Prod.ext rfl (zero_mul 1)

section Ends

variable {Q : M × ℝ → M × ℝ} {O : FixedOrientation (modelQ n) Q (j + 1)}
  {D : Euc n × ℝ → M × ℝ} {e : Euc n → M} {v : Euc n} {s c : ℝ}

/-- An equivariant tube preserves the orientations if it does so at a point of an end. -/
theorem preserves_linLine (hj : j ≤ n) (hD : IsLocalDiffeomorph (modelQ n) (modelQ n) ∞ D)
    (hQ : MDifferentiable (modelQ n) (modelQ n) Q)
    (hDQ : ∀ v s, D (linInvolution n j v, s) = Q (D (v, s))) (hv : linInvolution n j v = v)
    (he : MDifferentiableAt (𝓡 n) (𝓡 n) e v) (h : ∀ᶠ p in 𝓝 (v, s), D p = (e p.1, p.2 + c))
    (hO : O.Positive (e v, s + c)
      (consFrame (0, 1) fun i => (mfderiv (𝓡 n) (𝓡 n) e v (stdFrame n j i : Euc n) : Euc n))) :
    (linLine hj).Preserves O D := by
  have hL : MDifferentiable (𝓡 n) (𝓡 n) (linInvolution n j) :=
    (LongInvolution.lin hj).contMDiff.mdifferentiable (by simp)
  have hF : IsPreconnected {p : Euc n × ℝ | Prod.map (linInvolution n j) id p = p} := by
    convert (isPreconnected_fixed_linInvolution (n := n) (k := j)).prod
      (isPreconnected_univ (α := ℝ)) using 1
    ext p
    exact ⟨fun h => ⟨congrArg Prod.fst h, mem_univ _⟩, fun h => Prod.ext h.1 rfl⟩
  refine FixedOrientation.preserves_of_isPreconnected hD (hL.prodMap mdifferentiable_id) hQ
    (fun p => hDQ p.1 p.2) hF (x := (v, s)) (b := consFrame (0, 1) (stdFrame n j))
    (FixedOrientation.prodLine_positive_consFrame.2 ⟨hv, .refl _⟩) ?_
  exact hO.congr_point h.self_of_nhds.symm fun i =>
    congrFun (mfderiv_consFrame_of_end he h (stdFrame n j)) i

/-- The orientations at an end of a tube that preserves the orientations. -/
theorem positive_of_preserves_linLine {hj : j ≤ n} (hP : (linLine hj).Preserves O D)
    (hv : linInvolution n j v = v) (he : MDifferentiableAt (𝓡 n) (𝓡 n) e v)
    (h : ∀ᶠ p in 𝓝 (v, s), D p = (e p.1, p.2 + c)) : O.Positive (e v, s + c)
      (consFrame (0, 1) fun i => (mfderiv (𝓡 n) (𝓡 n) e v (stdFrame n j i : Euc n) : Euc n)) :=
  (hP (v, s) (consFrame (0, 1) (stdFrame n j)) (FixedOrientation.prodLine_positive_consFrame.2
    ⟨hv, .refl _⟩)).congr_point h.self_of_nhds fun i =>
      (congrFun (mfderiv_consFrame_of_end he h (stdFrame n j)) i).symm

end Ends

variable [T2Space M] [CompactSpace M] {A B : SmoothInvolution n k M}

/-- **Invariant tubes with product ends** in a cylinder `K` between `A` and `B`: an open embedding
`D` of `ℝⁿ × ℝ` that commutes with the involutions, given by an invariant chart `e₀` of `A` below
`a` and an invariant chart `e₁` of `B` above `b`, that preserves the orientations of the fixed sets.
-/
structure IsTube (K : Cylinder A B) (hk : k ≤ n) (D : Euc n × ℝ → M × ℝ)
    (e₀ e₁ : Euc n → M) (a b c : ℝ) : Prop where
  isLocalDiffeomorph : IsLocalDiffeomorph (modelQ n) (modelQ n) ∞ D
  injective : Function.Injective D
  apply_eq : ∀ v s, D (linInvolution n k v, s) = K (D (v, s))
  chart₀ : A.IsPositiveChart e₀
  chart₁ : B.IsPositiveChart e₁
  le : a ≤ b
  eq_lo : ∀ v, ∀ s ≤ a, D (v, s) = (e₀ v, s)
  eq_hi : ∀ v s, b ≤ s → D (v, s) = (e₁ v, s + c)
  preserves : (linLine hk).Preserves K.fo D

/-- **Invariant tubes exist.** -/
theorem Cylinder.exists_isTube (hM : Cech.IsModCohomologySphere 2 M n) (hk0 : k ≠ 0)
    (hk : k < n) (K : Cylinder A B) : ∃ D e₀ e₁ a b c, IsTube K hk.le D e₀ e₁ a b c := by
  obtain ⟨p, hp⟩ := A.exists_apply_eq
  obtain ⟨q, hq⟩ := B.exists_apply_eq
  obtain ⟨e, he, he0⟩ := exists_isPositiveChart hk A hp
  obtain ⟨G, hG, hGp, ⟨Z, hZ, hGZ⟩, -, -⟩ := exists_equivariant_diffeomorph_apply_eq K.involutive
    K.contMDiff (x := (p, K.lo - 1)) (y := (q, K.hi + 1))
    ((K.eq_lo _ _ (by linarith)).trans (by rw [hp]))
      ((K.eq_hi _ _ (by linarith)).trans (by rw [hq]))
    (K.isPreconnected_fixed hM hk0 hk)
  obtain ⟨R, hR⟩ := hZ.exists_bound_of_continuousOn continuous_snd.continuousOn
  let F : Euc n × ℝ → M × ℝ := G ∘ Prod.map e id
  have hF : IsLocalDiffeomorph (modelQ n) (modelQ n) ∞ F := fun z =>
    (he.isLocalDiffeomorph.prodMap (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph z).comp _ _
      (G.isLocalDiffeomorph _)
  obtain ⟨D, r, e₁, a, b, c, hr, hab, hD, hDi, hDK, hDa, hDb⟩ := exists_invariant_tube (n := n)
    (k := k) K.eq_hi
    hF (G.injective.comp (he.injective.prodMap Function.injective_id)) (lo := K.lo)
    (fun v s hs => by
      change G (e _, s) = K (G (e v, s))
      rw [← hG, K.eq_lo _ _ hs.le, he.apply_eq])
    he.injective (a := -R - 1) (fun v s hs => hGZ _ fun h => by
      have := (abs_le.1 (hR _ h)).1
      change -R ≤ s at this
      linarith) (s₀ := K.lo - 1) (by linarith) (by
        change K.hi < (G (e 0, K.lo - 1)).2
        rw [he0, hGp]
        exact lt_add_one _)
  have he₀ := he.comp_ballParam hk.le (map_zero (linInvolution n k)) hr
  have hDs := hD.contMDiff
  have he₁s : ContMDiff (𝓡 n) (𝓡 n) ∞ e₁ :=
    (contMDiff_fst.comp (hDs.comp (contMDiff_id.prodMk contMDiff_const))).congr
      fun v => (congrArg Prod.fst (hDb v b le_rfl)).symm
  have hlo : ∀ v, ∀ s < a, ∀ᶠ z in 𝓝 (v, s), D z = ((e ∘ ballParam 0 r) z.1, z.2 + 0) :=
    fun v s hs => by
      filter_upwards [(continuous_snd.tendsto (v, s)).eventually (gt_mem_nhds hs)] with z hz
      rw [add_zero]
      exact hDa z.1 z.2 (le_of_lt hz)
  have hhi : ∀ v s, b < s → ∀ᶠ z in 𝓝 (v, s), D z = (e₁ z.1, z.2 + c) := fun v s hs => by
    filter_upwards [(continuous_snd.tendsto (v, s)).eventually (lt_mem_nhds hs)] with z hz
      using hDb z.1 z.2 (le_of_lt hz)
  have he₁d : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ e₁ := fun v => by
    refine TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv he₁s.contMDiffOn isOpen_univ
      (mem_univ _) BoundarylessManifold.isInteriorPoint (by simp) (fun w w' h => ?_) rfl
    obtain ⟨L, hL⟩ := exists_continuousLinearEquiv_mfderiv (hD (v, b + 1))
    have h1 : ∀ w : Euc n, (mfderiv (modelQ n) (modelQ n) D (v, b + 1) (w, 0) : Euc n × ℝ) =
        (mfderiv (𝓡 n) (𝓡 n) e₁ v w, 0) := fun w =>
      congrFun (mfderiv_consFrame_of_end (he₁s.mdifferentiable (by simp) v)
        (hhi v _ (lt_add_one b)) (fun _ : Fin 1 => w)) 1
    exact congrArg (fun p : Euc n × ℝ => p.1) (L.injective ((hL _).trans ((h1 w).trans
      ((congrArg (·, (0 : ℝ)) h).trans ((h1 w').symm.trans (hL _).symm)))))
  have he₁i : Function.Injective e₁ := fun v w h => congrArg (fun p : Euc n × ℝ => p.1)
    (hDi ((hDb v b le_rfl).trans ((congrArg (·, b + c) h).trans (hDb w b le_rfl).symm)))
  -- the orientations
  obtain ⟨s, hs⟩ := exists_lt (min a K.lo)
  obtain ⟨s', hsb, hsK'⟩ : ∃ s', b < s' ∧ K.hi < s' + c :=
    ⟨max b (K.hi - c) + 1, by linarith [le_max_left b (K.hi - c)],
      by linarith [le_max_right b (K.hi - c)]⟩
  have hsa := hs.trans_le (min_le_left _ _)
  have hsK : s + 0 < K.lo := (add_zero s).trans_lt (hs.trans_le (min_le_right _ _))
  have hP := preserves_linLine (O := K.fo) hk.le hD (K.contMDiff.mdifferentiable (by simp)) hDK
    (map_zero _) (he₀.contMDiff.mdifferentiable (by simp) 0) (hlo 0 s hsa)
    (K.pos_lo _ _ hsK _ (he₀.fixedPositive 0 (map_zero _)))
  have hid : ∀ v s, D (linInvolution n n v, s) = Prod.map id id (D (v, s)) := fun v s => by
    rw [coe_linInvolution_self]
    rfl
  have hP' := preserves_linLine (O := A.orientation.prodLine mdifferentiable_id) le_rfl hD
    (mdifferentiable_id.prodMap mdifferentiable_id) hid (congrFun (coe_linInvolution_self n) 0)
    (he₀.contMDiff.mdifferentiable (by simp) 0) (hlo 0 s hsa)
    (FixedOrientation.prodLine_positive_consFrame.2 (he₀.positive 0))
  have he₁a : ∀ v, e₁ (linInvolution n k v) = B (e₁ v) := fun v => by
    have h1 := hDK v s'
    rw [hDb _ _ hsb.le, hDb _ _ hsb.le, K.eq_hi _ _ hsK'.le] at h1
    exact congrArg Prod.fst h1
  refine ⟨D, _, e₁, a, b, c, hD, hDi, hDK, he₀, ⟨he₁d, he₁i, he₁a, fun v => ?_, fun v hv => ?_⟩,
    hab, hDa, hDb, hP⟩
  · exact K.orientation_eq ▸ FixedOrientation.prodLine_positive_consFrame.1
      (positive_of_preserves_linLine hP' (congrFun (coe_linInvolution_self n) v)
        (he₁s.mdifferentiable (by simp) v) (hhi v s' hsb))
  · exact FixedOrientation.prodLine_positive_consFrame.1
      ((K.pos_hi_iff (by rw [← he₁a, hv]) hsK' _).1
      (positive_of_preserves_linLine hP hv (he₁s.mdifferentiable (by simp) v) (hhi v s' hsb)))

end TopComb.SmoothInvolution
