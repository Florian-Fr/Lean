module

public import TopComb.TransformationGroups.SphereInvolutions.Tube
public import TopComb.TransformationGroups.SphereInvolutions.FixedCylinder
public import TopComb.TransformationGroups.SphereInvolutions.SumClasses

/-!
# `L`-equivalence is compatible with the connected sum

Bredon, *Introduction to Compact Transformation Groups*, p. 338. A long involution is inserted into
a cylinder along an invariant tube that connects the ends.

* `TopComb.SphereInvolution.IsTube K D`: equivariant tubes with product ends;
* `TopComb.SphereInvolution.Cylinder.exists_isTube`: invariant tubes exist;
* `TopComb.SphereInvolution.IsTube.nonempty_cylinder`: the insertion along a tube;
* `TopComb.SphereInvolution.IsSum.lEquivalent`: sums of `L`-equivalent objects are `L`-equivalent.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric Module

open scoped Manifold ContDiff

namespace TopComb

open SphereInvolution

variable {n k j : ℕ}

theorem FixedOrientation.prodLine_positive_consFrame {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] {T : M → M} {o : FixedOrientation I T k}
    {hT : MDifferentiable I I T} {x : M} {t : ℝ} {b : Fin k → E} :
    (o.prodLine hT).Positive (x, t) (consFrame (0, 1) b) ↔ o.Positive x b :=
  ⟨fun ⟨d, hc, h⟩ => by
    have h1 : (0 : E) - ((1 : ℝ) / 1) • (0 : E) ∈ Submodule.span ℝ (range (d : Fin k → E)) := by
      rw [smul_zero, sub_zero]
      exact Submodule.zero_mem _
    exact (hc.iff_sameSide _).2 ((sameSide_consFrame_iff one_pos one_pos h1).1 h),
    fun h => ⟨b, h, .refl _⟩⟩

/-- **Frames at a product end.** -/
theorem mfderiv_consFrame_of_end {D : Euc n × ℝ → USph n × ℝ} {e : Euc n → USph n} {v : Euc n}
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

/-- The orientation of the fixed set of `L × id` for the linear involution `L`. -/
def linLine (hj : j ≤ n) : FixedOrientation (modelQ n)
    (Prod.map (linInvolution n j) id : Euc n × ℝ → Euc n × ℝ) (j + 1) :=
  (LongInvolution.lin hj).fixedOrientation.prodLine
    ((LongInvolution.lin hj).contMDiff.mdifferentiable (by simp))

section Ends

variable {Q : USph n × ℝ → USph n × ℝ} {O : FixedOrientation (modelQ n) Q (j + 1)}
  {D : Euc n × ℝ → USph n × ℝ} {e : Euc n → USph n} {v : Euc n} {s c : ℝ}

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

namespace SphereInvolution

variable {A B C A' B' C' : SphereInvolution n k}

/-- **Invariant tubes with product ends** in a cylinder `K` between `A` and `B`: an open embedding
`D` of `ℝⁿ × ℝ` that commutes with the involutions, given by an invariant chart `e₀` of `A` below
`a` and an invariant chart `e₁` of `B` above `b`, that preserves the orientations of the fixed sets.
-/
structure IsTube (K : Cylinder A B) (hk : k ≤ n) (D : Euc n × ℝ → USph n × ℝ)
    (e₀ e₁ : Euc n → USph n) (a b c : ℝ) : Prop where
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
theorem Cylinder.exists_isTube (hk0 : k ≠ 0) (hk : k < n) (K : Cylinder A B) :
    ∃ D e₀ e₁ a b c, IsTube K hk.le D e₀ e₁ a b c := by
  obtain ⟨p, hp⟩ := A.exists_apply_eq
  obtain ⟨q, hq⟩ := B.exists_apply_eq
  obtain ⟨e, he, he0⟩ := exists_isPositiveChart hk A hp
  obtain ⟨G, hG, hGp, ⟨Z, hZ, hGZ⟩, -, -⟩ := exists_equivariant_diffeomorph_apply_eq K.involutive
    K.contMDiff (x := (p, K.lo - 1)) (y := (q, K.hi + 1))
    ((K.eq_lo _ _ (by linarith)).trans (by rw [hp]))
      ((K.eq_hi _ _ (by linarith)).trans (by rw [hq]))
    (K.isPreconnected_fixed hk0 hk)
  obtain ⟨R, hR⟩ := hZ.exists_bound_of_continuousOn continuous_snd.continuousOn
  let F : Euc n × ℝ → USph n × ℝ := G ∘ Prod.map e id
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

/-! ### Insertion along a tube -/

section Insertion

variable {K : Cylinder A B} {hk : k ≤ n} {D : Euc n × ℝ → USph n × ℝ} {e₀ e₁ : Euc n → USph n}
  {a b c : ℝ} (H : IsTube K hk D e₀ e₁ a b c) (t : LongInvolution n k)

/-- The part of the tube in which a cylinder is changed. -/
def tubeCore (D : Euc n × ℝ → USph n × ℝ) : Set (USph n × ℝ) := D '' (closedBall 0 1 ×ˢ univ)

/-- The insertion of `t × id` along a tube. -/
def tubeInsert (K : Cylinder A B) (D : Euc n × ℝ → USph n × ℝ) (t : LongInvolution n k) :
    USph n × ℝ → USph n × ℝ := graft D (D ∘ Prod.map t id) K

include H

theorem IsTube.isClosed_tubeCore : IsClosed (tubeCore D) := by
  have h1 : tubeCore D = (e₀ '' closedBall 0 1) ×ˢ Iic a ∪ D '' (closedBall 0 1 ×ˢ Icc a b) ∪
      (e₁ '' closedBall 0 1) ×ˢ Ici (b + c) := by
    ext z
    constructor
    · rintro ⟨⟨v, s⟩, ⟨hv, -⟩, rfl⟩
      rcases le_total s a with h | h
      · rw [H.eq_lo v s h]
        exact Or.inl (Or.inl ⟨mem_image_of_mem _ hv, h⟩)
      rcases le_total s b with h' | h'
      · exact Or.inl (Or.inr (mem_image_of_mem _ ⟨hv, h, h'⟩))
      · rw [H.eq_hi v s h']
        exact Or.inr ⟨mem_image_of_mem _ hv, add_le_add_left h' c⟩
    · rintro ((⟨⟨v, hv, h1⟩, h2⟩ | ⟨p, hp, rfl⟩) | ⟨⟨v, hv, h1⟩, h2⟩)
      · exact ⟨(v, z.2), ⟨hv, mem_univ _⟩, (H.eq_lo v _ h2).trans (Prod.ext h1 rfl)⟩
      · exact mem_image_of_mem _ ⟨hp.1, mem_univ _⟩
      · exact ⟨(v, z.2 - c), ⟨hv, mem_univ _⟩, (H.eq_hi v _ (le_sub_iff_add_le.2 h2)).trans
          (Prod.ext h1 (sub_add_cancel _ _))⟩
  rw [h1]
  have hc := isCompact_closedBall (0 : Euc n) 1
  exact (((hc.image H.chart₀.contMDiff.continuous).isClosed.prod isClosed_Iic).union
    ((hc.prod isCompact_Icc).image H.isLocalDiffeomorph.contMDiff.continuous).isClosed).union
      ((hc.image H.chart₁.contMDiff.continuous).isClosed.prod isClosed_Ici)

theorem IsTube.comp_long : ∀ p ∉ closedBall (0 : Euc n) 1 ×ˢ (univ : Set ℝ),
    (D ∘ Prod.map t id) p = K (D p) := fun p hp => by
  change D (t p.1, p.2) = K (D (p.1, p.2))
  rw [t.eq_lin_of_notMem fun h => hp ⟨h, mem_univ _⟩, H.apply_eq]

theorem IsTube.contMDiff_tubeInsert : ContMDiff (modelQ n) (modelQ n) ∞ (tubeInsert K D t) :=
  contMDiff_graft H.injective H.isLocalDiffeomorph (H.comp_long t) H.isClosed_tubeCore
    (H.isLocalDiffeomorph.contMDiff.comp (t.contMDiff.prodMap contMDiff_id))
      fun z _ => K.contMDiff z

theorem IsTube.involutive_tubeInsert : Function.Involutive (tubeInsert K D t) := by
  refine graft_involutive (C := closedBall 0 1 ×ˢ univ) H.injective
    (fun p => Prod.ext (t.involutive p.1) rfl) K.involutive (H.comp_long t) fun z hz => ?_
  rintro ⟨⟨v, s⟩, ⟨hv, -⟩, h⟩
  refine hz ⟨(linInvolution n k v, s), ⟨?_, mem_univ _⟩, ?_⟩
  · rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]
    exact mem_closedBall_zero_iff.1 hv
  · rw [H.apply_eq, h, K.involutive]

/-- The orientation of the fixed set of the insertion. -/
def IsTube.fo : FixedOrientation (modelQ n) (tubeInsert K D t) (k + 1) :=
  (t.fixedOrientation.prodLine (t.contMDiff.mdifferentiable (by simp))).glue
    (C := closedBall 0 1 ×ˢ univ) H.injective H.isLocalDiffeomorph H.isClosed_tubeCore
    ((t.contMDiff.prodMap contMDiff_id).mdifferentiable (by simp))
    ((H.contMDiff_tubeInsert t).mdifferentiable (by simp))
    (fun p => (graft_apply (g := D ∘ Prod.map t id) (J := K) H.injective p).symm)
    (fun _ hz => eventuallyEq_graft H.injective (H.comp_long t) H.isClosed_tubeCore hz)
    K.fo fun p hp b => by
      have hv : p.1 ∉ closedBall (0 : Euc n) 1 := fun h => hp ⟨h, mem_univ _⟩
      by_cases h : linInvolution n k p.1 = p.1
      · have h1 := H.preserves.positive_iff (x := p) (Prod.ext h rfl) (H.isLocalDiffeomorph p) b
        refine Iff.trans ?_ h1.symm
        have h2 := t.positive p.1 (not_le.1 fun h => hv (mem_closedBall_zero_iff.2 h)) h
        exact (FixedOrientation.prodLine_positive_iff h2 b).trans
          (FixedOrientation.prodLine_positive_iff (o := (LongInvolution.lin hk).fixedOrientation)
            (x := p.1) ⟨h, .refl _⟩ b).symm
      · refine iff_of_false (fun h' => h ?_) fun h' => h ?_
        · rw [← t.eq_lin_of_notMem hv]
          exact congrArg Prod.fst (FixedOrientation.apply_eq_of_positive _ h')
        · have h1 := K.fo.apply_eq_of_positive h'
          rw [← H.apply_eq p.1 p.2] at h1
          exact congrArg (fun p : Euc n × ℝ => p.1) (H.injective h1)

/-- **The ends of the insertion.** At a level at which the tube is a product with the invariant
chart `e` and the cylinder is a product with `A₀`, the insertion is the insertion of `t` into `A₀`.
-/
theorem IsTube.tubeInsert_end {hk0 : k ≠ 0} {A₀ : SphereInvolution n k} {e : Euc n → USph n}
    (he : A₀.IsPositiveChart e) {τ d : ℝ}
    (h₁ : ∀ v, ∀ᶠ p in 𝓝 (v, τ - d), D p = (e p.1, p.2 + d))
    (h₂ : ∀ v ∈ closedBall (0 : Euc n) 1, ∀ s, (D (v, s)).2 = τ → s = τ - d)
    (h₃ : ∀ x, K (x, τ) = (A₀ x, τ)) (h₄ : ∀ x b, A₀.fixedOrientation.Positive x b →
      K.fo.Positive (x, τ) (consFrame (0, 1) b)) :
    (∀ x, tubeInsert K D t (x, τ) = (ins hk0 hk A₀ e he t x, τ)) ∧
      ∀ x b, (ins hk0 hk A₀ e he t).fixedOrientation.Positive x b →
        (H.fo t).Positive (x, τ) (consFrame (0, 1) b) := by
  have h₅ : ∀ v, D (v, τ - d) = (e v, τ) := fun v =>
    (h₁ v).self_of_nhds.trans (Prod.ext rfl (sub_add_cancel τ d))
  have h₆ : ∀ x, x ∉ e '' closedBall 0 1 → (x, τ) ∉ tubeCore D := fun x hx => by
    rintro ⟨⟨v, s⟩, ⟨hv, -⟩, h⟩
    have h7 := h₂ v hv s (congrArg Prod.snd h)
    rw [h7, h₅] at h
    exact hx ⟨v, hv, congrArg Prod.fst h⟩
  have h₇ : ∀ v, tubeInsert K D t (e v, τ) = (e (t v), τ) := fun v => by
    rw [← h₅ v, ← h₅ (t v)]
    exact graft_apply H.injective _
  have h₈ : ∀ x, tubeInsert K D t (x, τ) = (ins hk0 hk A₀ e he t x, τ) := fun x => by
    rcases mem_range_or_notMem_image x e (closedBall 0 1) with ⟨v, rfl⟩ | hx
    · rw [h₇, ins_apply]
    · rw [ins_of_notMem he hx, ← h₃]
      exact graft_of_notMem_image H.injective (H.comp_long t) (h₆ x hx)
  refine ⟨h₈, fun x b hb => ⟨(h₈ x).trans (congrArg (·, τ)
    (FixedOrientation.apply_eq_of_positive _ hb)), ?_⟩⟩
  rcases hb.2 with ⟨hx, h⟩ | ⟨v, w, rfl, hw, h⟩
  · exact Or.inl ⟨h₆ x hx, h₄ x b h⟩
  · refine Or.inr ⟨(v, τ - d), consFrame (0, 1) w, h₅ v,
      FixedOrientation.prodLine_positive_consFrame.2 hw, fun i => ?_⟩
    refine Eq.trans ?_ (congrFun (mfderiv_consFrame_of_end
      (he.contMDiff.mdifferentiable (by simp) v) (h₁ v) w) i).symm
    exact congrFun (congrArg (consFrame ((0 : Euc n), (1 : ℝ))) (funext h)) i

/-- **Insertion along a tube**: the cylinder between the insertions of `t` at the ends. -/
theorem IsTube.nonempty_cylinder (hk0 : k ≠ 0) : Nonempty (Cylinder
    (ins hk0 hk A e₀ H.chart₀ t) (ins hk0 hk B e₁ H.chart₁ t)) := by
  obtain ⟨R, hR⟩ := ((isCompact_closedBall (0 : Euc n) 1).prod
    (isCompact_Icc (a := a) (b := b))).exists_bound_of_continuousOn
      (continuous_snd.comp H.isLocalDiffeomorph.contMDiff.continuous).continuousOn
  have h0 : (0 : Euc n) ∈ closedBall (0 : Euc n) 1 := mem_closedBall_self zero_le_one
  have hRa : a ≤ R := by
    have h := (abs_le.1 (hR (0, a) ⟨h0, le_rfl, H.le⟩)).2
    rwa [Function.comp_apply, H.eq_lo _ _ le_rfl] at h
  have hRb : -R ≤ b + c := by
    have h := (abs_le.1 (hR (0, b) ⟨h0, H.le, le_rfl⟩)).1
    rwa [Function.comp_apply, H.eq_hi _ _ le_rfl] at h
  have hlo : ∀ τ ≤ min (min a K.lo) (-R) - 1, _ := fun τ hτ => by
    have h1 : τ < a := by linarith [min_le_left (min a K.lo) (-R), min_le_left a K.lo]
    have h2 : τ < K.lo := by linarith [min_le_left (min a K.lo) (-R), min_le_right a K.lo]
    have h3 : τ < -R := by linarith [min_le_right (min a K.lo) (-R)]
    refine H.tubeInsert_end t (hk0 := hk0) H.chart₀ (τ := τ) (d := 0) (fun v => ?_)
      (fun v hv s hs => ?_) (fun x => K.eq_lo x τ h2.le) fun x b hb => K.pos_lo x τ h2 b hb
    · rw [sub_zero]
      filter_upwards [(continuous_snd.tendsto (v, τ)).eventually (gt_mem_nhds h1)] with p hp
      rw [add_zero]
      exact H.eq_lo p.1 p.2 (le_of_lt hp)
    · rcases le_total s a with h4 | h4
      · rw [H.eq_lo v s h4] at hs
        exact hs.trans (sub_zero τ).symm
      rcases le_total s b with h5 | h5
      · have h6 := (abs_le.1 (hR (v, s) ⟨hv, h4, h5⟩)).1
        rw [Function.comp_apply, hs] at h6
        exact absurd h3 h6.not_gt
      · rw [H.eq_hi v s h5] at hs
        change s + c = τ at hs
        linarith
  have hhi : ∀ τ, max (max (b + c) K.hi) R + 1 ≤ τ → _ := fun τ hτ => by
    have h1 : b < τ - c := by
      linarith [le_max_left (max (b + c) K.hi) R, le_max_left (b + c) K.hi]
    have h2 : K.hi < τ := by linarith [le_max_left (max (b + c) K.hi) R, le_max_right (b + c) K.hi]
    have h3 : R < τ := by linarith [le_max_right (max (b + c) K.hi) R]
    refine H.tubeInsert_end t (hk0 := hk0) H.chart₁ (τ := τ) (d := c) (fun v => ?_)
      (fun v hv s hs => ?_) (fun x => K.eq_hi x τ h2.le) fun x b hb => K.pos_hi x τ h2 b hb
    · filter_upwards [(continuous_snd.tendsto (v, τ - c)).eventually (lt_mem_nhds h1)] with p hp
        using H.eq_hi p.1 p.2 (le_of_lt hp)
    · rcases le_total b s with h4 | h4
      · rw [H.eq_hi v s h4] at hs
        exact eq_sub_of_add_eq hs
      rcases le_total a s with h5 | h5
      · have h6 := (abs_le.1 (hR (v, s) ⟨hv, h5, h4⟩)).2
        rw [Function.comp_apply, hs] at h6
        exact absurd h3 h6.not_gt
      · rw [H.eq_lo v s h5] at hs
        change s = τ at hs
        linarith
  exact ⟨{
    toFun := tubeInsert K D t
    contMDiff := H.contMDiff_tubeInsert t
    involutive := H.involutive_tubeInsert t
    lo := min (min a K.lo) (-R) - 1
    hi := max (max (b + c) K.hi) R + 1
    eq_lo := fun x τ hτ => (hlo τ hτ).1 x
    eq_hi := fun x τ hτ => (hhi τ hτ).1 x
    orientation_eq := K.orientation_eq
    fo := H.fo t
    pos_lo := fun x τ hτ => (hlo τ hτ.le).2 x
    pos_hi := fun x τ hτ => (hhi τ hτ.le).2 x }⟩

end Insertion

/-! ### Sums of `L`-equivalent objects -/

variable {hk0 : k ≠ 0} {hk : k ≤ n}

theorem IsSum.lEquivalent_left (hk' : k < n) (h : IsSum hk0 hk A B C) (h' : IsSum hk0 hk A' B C')
    (hA : A.LEquivalent A') : C.LEquivalent C' := by
  obtain ⟨A₀, A₁, hA₀, hA₁, ⟨K⟩⟩ := hA.cylEquivalent
  obtain ⟨t, ht⟩ := exists_equivalent_cpt hk0 hk hk' B
  obtain ⟨D, e₀, e₁, a, b, c, H⟩ := K.exists_isTube hk0 hk'
  exact CylEquivalent.lEquivalent ⟨_, _,
    h.equivalent hk' ⟨e₀, H.chart₀, t, ht, .refl _⟩ hA₀ (.refl B),
    h'.equivalent hk' ⟨e₁, H.chart₁, t, ht, .refl _⟩ hA₁ (.refl B), H.nonempty_cylinder t hk0⟩

/-- **Sums of `L`-equivalent objects are `L`-equivalent** (Bredon, *Introduction to Compact
Transformation Groups*, p. 338). -/
theorem IsSum.lEquivalent (hk' : k < n) (h : IsSum hk0 hk A B C) (h' : IsSum hk0 hk A' B' C')
    (hA : A.LEquivalent A') (hB : B.LEquivalent B') : C.LEquivalent C' := by
  obtain ⟨E, hE⟩ := exists_isSum hk0 hk hk' A' B
  exact (h.lEquivalent_left hk' hE hA).trans
    ((hE.comm hk').lEquivalent_left hk' (h'.comm hk') hB)

end SphereInvolution

end TopComb
