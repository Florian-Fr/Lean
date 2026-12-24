module

public import TopComb.EquivariantHomotopy.StableCohomotopy.SphereCofibre

/-!
# The collapse map `S(W ⊕ V)⁺ ∧ X → S^W ∧ S(V)⁺ ∧ X`

Let `V` and `W` be complex representations of a finite group. The set of the points `(w, v)` of the
unit sphere `S(W ⊕ V)` with `|w| < |v|` is an open tubular neighbourhood of `S(V)`, with normal
bundle `S(V) × W`. The collapse map of this neighbourhood is
`SphereCofibre.collapse : S(W ⊕ V)⁺ ∧ X → S^W ∧ S(V)⁺ ∧ X`,
`(w, v) ∧ x ↦ (w / (|v| - |w|)) ∧ v / |v| ∧ x` for `|w| < |v|`, and `(w, v) ∧ x ↦ pt` for
`|w| ≥ |v|`. It is compatible with the cofibre sequences `S(V)⁺ ∧ X → X → S^V ∧ X`:

* `collapse_comp_proj`: its composite with `S^W ∧ S(V)⁺ ∧ X → S^W ∧ X` is homotopic to the composite
  of the projection `S(W ⊕ V)⁺ ∧ X → X` and the zero section `X → S^W ∧ X`;
* `boundary_comp_collapse`: up to homotopy and the exchange of `S¹` and `S^W`, the composite
  `S^{W ⊕ V} ∧ X → S¹ ∧ S(W ⊕ V)⁺ ∧ X → S¹ ∧ S^W ∧ S(V)⁺ ∧ X` is the suspension with `S^W` of the
  map `S^V ∧ X → S¹ ∧ S(V)⁺ ∧ X`.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory unitInterval TauCeti OnePoint Filter

universe u v w

namespace TopComb

open PointedGSpace ComplexRep

namespace SphereCofibre

variable {G : Type u} [Group G] [Finite G] {V W U : ComplexRep G}

/-! ### Coordinates of a direct sum -/

section Coordinates

variable (φ : (W × V) ≃ₗ[ℂ] U)

/-- The coordinate in `W` of a point of `U ≅ W ⊕ V`. -/
def fstPart (u : U) : W := (φ.symm u).1

/-- The coordinate in `V` of a point of `U ≅ W ⊕ V`. -/
def sndPart (u : U) : V := (φ.symm u).2

omit [Finite G] in
theorem continuous_fstPart : Continuous (fstPart φ) :=
  continuous_fst.comp φ.symm.toContinuousLinearEquiv.continuous

omit [Finite G] in
theorem continuous_sndPart : Continuous (sndPart φ) :=
  continuous_snd.comp φ.symm.toContinuousLinearEquiv.continuous

omit [Finite G] in
theorem fstPart_apply (w : W) (v : V) : fstPart φ (φ (w, v)) = w :=
  congrArg Prod.fst (φ.symm_apply_apply (w, v))

omit [Finite G] in
theorem sndPart_apply (w : W) (v : V) : sndPart φ (φ (w, v)) = v :=
  congrArg Prod.snd (φ.symm_apply_apply (w, v))

omit [Finite G] in
theorem fstPart_real_smul (t : ℝ) (u : U) : fstPart φ (t • u) = t • fstPart φ u :=
  congrArg Prod.fst ((φ.symm.restrictScalars ℝ).map_smul t u)

omit [Finite G] in
theorem sndPart_real_smul (t : ℝ) (u : U) : sndPart φ (t • u) = t • sndPart φ u :=
  congrArg Prod.snd ((φ.symm.restrictScalars ℝ).map_smul t u)

omit [Finite G] in
theorem eq_zero_of_parts {u : U} (h : fstPart φ u = 0) (h' : sndPart φ u = 0) : u = 0 :=
  φ.symm.map_eq_zero_iff.1 (Prod.ext h h')

variable {φ} (hφ : ∀ (g : G) p, φ (g • p) = g • φ p)

include hφ

omit [Finite G] in
theorem symm_smul (g : G) (u : U) : φ.symm (g • u) = g • φ.symm u := by
  rw [LinearEquiv.symm_apply_eq, hφ, φ.apply_symm_apply]

omit [Finite G] in
theorem fstPart_smul (g : G) (u : U) : fstPart φ (g • u) = g • fstPart φ u :=
  congrArg Prod.fst (symm_smul hφ g u)

omit [Finite G] in
theorem sndPart_smul (g : G) (u : U) : sndPart φ (g • u) = g • sndPart φ u :=
  congrArg Prod.snd (symm_smul hφ g u)

omit hφ in
variable (φ) in
/-- The norm of a point of `W ⊕ V` is bounded by a multiple of the maximum of the norms of its
coordinates. -/
theorem exists_gauge_le : ∃ K : ℝ, 1 ≤ K ∧ ∀ u : U,
    U.gauge u ≤ K * max (W.gauge (fstPart φ u)) (V.gauge (sndPart φ u)) := by
  have hK := (W.isCompact_gauge_le 1).prod (V.isCompact_gauge_le 1)
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn (f := fun p ↦ U.gauge (φ p))
    (U.continuous_gauge.comp φ.toContinuousLinearEquiv.continuous).continuousOn
  have h1 : ∀ u : U, W.gauge (fstPart φ u) ≤ 1 → V.gauge (sndPart φ u) ≤ 1 → U.gauge u ≤ R :=
    fun u hw hv ↦ by
      have := (le_abs_self _).trans (hR (φ.symm u) ⟨hw, hv⟩)
      rwa [φ.apply_symm_apply] at this
  refine ⟨max R 1, le_max_right _ _, fun u ↦ ?_⟩
  set m := max (W.gauge (fstPart φ u)) (V.gauge (sndPart φ u)) with hm
  rcases (le_max_of_le_left (W.gauge_nonneg _) : 0 ≤ m).eq_or_lt with h | h
  · have h2 : W.gauge (fstPart φ u) = 0 :=
      le_antisymm (h ▸ le_max_left _ _) (W.gauge_nonneg _)
    have h3 : V.gauge (sndPart φ u) = 0 :=
      le_antisymm (h ▸ le_max_right _ _) (V.gauge_nonneg _)
    rw [eq_zero_of_parts φ (W.eq_zero_of_gauge h2) (V.eq_zero_of_gauge h3), U.gauge_zero,
      show m = 0 from h.symm, mul_zero]
  · have h2 := h1 (m⁻¹ • u)
      (by rw [fstPart_real_smul, gauge_real_smul, abs_of_pos (inv_pos.2 h), inv_mul_le_iff₀ h,
            mul_one]; exact le_max_left _ _)
      (by rw [sndPart_real_smul, gauge_real_smul, abs_of_pos (inv_pos.2 h), inv_mul_le_iff₀ h,
            mul_one]; exact le_max_right _ _)
    rw [gauge_real_smul, abs_of_pos (inv_pos.2 h), inv_mul_le_iff₀ h, mul_comm] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h.le)

end Coordinates

variable [TopologicalSpace G] [DiscreteTopology G] {X : PointedGSpace.{u} G}

/-! ### The collapse map -/

section Collapse

variable (φ : (W × V) ≃ₗ[ℂ] U) (hφ : ∀ (g : G) p, φ (g • p) = g • φ p)

/-- The number `|v| - |w|` for a point `(w, v)` of `W ⊕ V`. -/
def excess (u : U) : ℝ := V.gauge (sndPart φ u) - W.gauge (fstPart φ u)

omit [TopologicalSpace G] [DiscreteTopology G] in
theorem continuous_excess : Continuous (excess φ) :=
  (V.continuous_gauge.comp (continuous_sndPart φ)).sub
    (W.continuous_gauge.comp (continuous_fstPart φ))

/-- The function `S(W ⊕ V) × X → S^W ∧ S(V)⁺ ∧ X`. -/
def collapseFun (s : U.Sphere) (x : X) : (suspension W).obj (half V X) :=
  dirElim (sndPart φ s.vec)
    (fun r ↦ Smash.mk (homog (fstPart φ s.vec) (excess φ s.vec)) (pt r x))
      ((suspension W).obj (half V X)).pt

theorem continuous_collapseFun :
    Continuous fun p : U.Sphere × X ↦ (collapseFun φ p.1 p.2 : (suspension W).obj (half V X)) := by
  have hs : Continuous fun p : U.Sphere × X ↦ p.1.vec := Sphere.continuous_vec.comp continuous_fst
  refine continuous_dirElim (v := fun p : U.Sphere × X ↦ sndPart φ p.1.vec)
    ((continuous_sndPart φ).comp hs) ?_ continuous_const fun p hp ↦ ?_
  · refine (continuous_smash_mk (Y := half V X) ((continuous_homog ((continuous_fstPart φ).comp hs)
      ((continuous_excess φ).comp hs) fun p hp h ↦ ?_).comp continuous_fst)
        (continuous_pt continuous_snd (continuous_snd.comp continuous_fst))).continuousOn
    refine p.1.vec_ne_zero (eq_zero_of_parts φ h (V.eq_zero_of_gauge ?_))
    change fstPart φ p.1.vec = 0 at h
    change excess φ p.1.vec ≤ 0 at hp
    rw [excess, h, W.gauge_zero, sub_zero] at hp
    exact le_antisymm hp (V.gauge_nonneg _)
  · have h0 : excess φ p.1.vec < 0 := by
      rw [excess, hp, V.gauge_zero, zero_sub, neg_lt_zero]
      exact gauge_pos fun h ↦ p.1.vec_ne_zero (eq_zero_of_parts φ h hp)
    filter_upwards [((continuous_excess φ).comp hs).continuousAt.eventually (gt_mem_nhds h0)]
      with p' hp' r
    exact (congrArg (fun z ↦ (Smash.mk z (pt r p'.2) : (suspension W).obj (half V X)))
      (homog_of_nonpos (le_of_lt hp') _)).trans (Smash.mk_left _)

variable {φ}

omit [TopologicalSpace G] [DiscreteTopology G] in
include hφ in
theorem excess_smul (g : G) (u : U) : excess φ (g • u) = excess φ u := by
  rw [excess, excess, fstPart_smul hφ, sndPart_smul hφ, ComplexRep.gauge_smul,
    ComplexRep.gauge_smul]

omit [TopologicalSpace G] [DiscreteTopology G] in
theorem dirElim_smul {T : Type*} [MulAction G T] (g : G) (v : V) {Φ Ψ : V.Sphere → T} {t : T}
    (h : ∀ s, Φ (g • s) = g • Ψ s) (ht : g • t = t) :
    dirElim (g • v) Φ t = g • dirElim v Ψ t := by
  by_cases hv : v = 0
  · rw [hv, smul_zero, dirElim_zero, dirElim_zero, ht]
  · have hv' : g • v ≠ 0 := (smul_ne_zero_iff_ne g).2 hv
    rw [dirElim_of_ne hv, dirElim_of_ne hv', dir_smul g v hv, h]

variable (X) in
/-- **The collapse map `S(W ⊕ V)⁺ ∧ X → S^W ∧ S(V)⁺ ∧ X`**,
`(w, v) ∧ x ↦ (w / (|v| - |w|)) ∧ v / |v| ∧ x` for `|w| < |v|`. -/
def collapse : half U X ⟶ (suspension W).obj (half V X) :=
  RelSmash.desc (E := GTopPair.ofSpace U.Sphere) (collapseFun φ) (continuous_collapseFun φ)
    (fun g s x ↦ by
      unfold collapseFun
      rw [Sphere.vec_smul, sndPart_smul hφ, fstPart_smul hφ, excess_smul hφ]
      refine dirElim_smul g _ (fun r ↦ ?_) (((suspension W).obj (half V X)).smul_pt g)
      rw [homog_smul]
      rfl) (fun _ hs ↦ hs.elim) fun s ↦ dirElim_eq _ fun r ↦ by
      rw [pt_base]
      exact Smash.mk_right _

theorem collapse_pt (s : U.Sphere) (x : X) :
    (map (collapse X hφ)).1 (pt s x) = collapseFun φ s x := rfl

/-- The collapse maps are natural in `X`. -/
theorem collapse_naturality {Y : PointedGSpace.{u} G} (f : X ⟶ Y) :
    RelSmash.map (𝟙 _) f ≫ collapse Y hφ =
      collapse X hφ ≫ (suspension W).map (RelSmash.map (𝟙 _) f) :=
  RelSmash.hom_ext fun s x ↦ by
    refine Eq.trans ?_ (apply_dirElim (PointedGSpace.map ((suspension W).map
      (RelSmash.map (𝟙 (GTopPair.ofSpace V.Sphere)) f))).1 (sndPart φ (Sphere.vec s))
        (fun r ↦ Smash.mk (homog (fstPart φ (Sphere.vec s)) (excess φ (Sphere.vec s))) (pt r x))
          ((suspension W).obj (half V X)).pt).symm
    rfl

/-- **The composite `S(W ⊕ V)⁺ ∧ X → S^W ∧ S(V)⁺ ∧ X → S^W ∧ X` is homotopic to the composite of the
projection to `X` and the zero section.** -/
theorem collapse_comp_proj : Homotopic (collapse X hφ ≫ (suspension W).map (proj V X))
    (proj U X ≫ zeroSection W X) := by
  have hs : Continuous fun p : I × (U.Sphere × X) ↦ p.2.1.vec :=
    Sphere.continuous_vec.comp (continuous_fst.comp continuous_snd)
  have ht : Continuous fun p : I × (U.Sphere × X) ↦ (p.1 : ℝ) := by fun_prop
  refine RelSmash.homotopic_of (E := GTopPair.ofSpace U.Sphere)
    (fun t s x ↦ (Smash.mk (homog ((1 - (t : ℝ)) • fstPart φ (Sphere.vec s))
      ((1 - (t : ℝ)) * excess φ (Sphere.vec s) + t)) x : (suspension W).obj X))
    (continuous_smash_mk (Y := X) (continuous_homog
      ((continuous_const.sub ht).smul ((continuous_fstPart φ).comp hs))
      (((continuous_const.sub ht).mul ((continuous_excess φ).comp hs)).add ht) ?_)
        (continuous_snd.comp continuous_snd))
    (fun g t s x ↦ ?_) (fun _ _ hs ↦ hs.elim) (fun _ _ ↦ Smash.mk_right _) (fun s x ↦ ?_)
    fun s x ↦ ?_
  · rintro ⟨t, s, x⟩ hp h
    dsimp only at hp h
    rcases t.2.2.eq_or_lt with h1 | h1
    · rw [h1] at hp
      norm_num at hp
    · have h2 : fstPart φ s.vec = 0 := (smul_eq_zero.1 h).resolve_left (sub_pos.2 h1).ne'
      have h3 : 0 < V.gauge (sndPart φ s.vec) :=
        gauge_pos fun h' ↦ s.vec_ne_zero (eq_zero_of_parts φ h2 h')
      rw [excess, h2, W.gauge_zero, sub_zero] at hp
      nlinarith [t.2.1, mul_pos (sub_pos.2 h1) h3]
  · refine congrArg (Smash.mk · (g • x)) ?_
    rw [Sphere.vec_smul, fstPart_smul hφ, excess_smul hφ, ← homog_smul]
    exact congrArg (homog · _) (smul_comm g _ _).symm
  · refine Eq.trans ?_ (apply_dirElim (map ((suspension W).map (proj V X))).1
      (sndPart φ (Sphere.vec s)) (fun r ↦ Smash.mk (homog (fstPart φ (Sphere.vec s))
        (excess φ (Sphere.vec s))) (pt r x)) ((suspension W).obj (half V X)).pt).symm
    rw [Icc.coe_zero, sub_zero, one_smul, one_mul, add_zero]
    by_cases hv : sndPart φ (Sphere.vec s) = 0
    · rw [hv, dirElim_zero, homog_of_nonpos]
      · exact (Smash.mk_left _).trans (map ((suspension W).map (proj V X))).2.symm
      · rw [excess, hv, V.gauge_zero, zero_sub, neg_nonpos]
        exact W.gauge_nonneg _
    · rw [dirElim_of_ne hv]
      rfl
  · rw [Icc.coe_one, sub_self, zero_smul, zero_mul, zero_add, homog_one]
    rfl

end Collapse

/-! ### Compatibility with the maps `S^V ∧ X → S¹ ∧ S(V)⁺ ∧ X` -/

section Boundary

variable (V W X) in
/-- The space `S^W ∧ S¹ ∧ S(V)⁺ ∧ X`. -/
abbrev target : PointedGSpace.{u} G :=
  (suspension W).obj ((suspension (TrivialRep G 1)).obj (half V X))

/-- The point `(w / a) ∧ t ∧ v / |v| ∧ x`, where `t` is given by the number `f`. -/
def compressFun (w : W) (v : V) (a f : ℝ) (x : X) : target V W X :=
  dirElim v (fun r ↦ Smash.mk (homog w a) (Smash.mk (lineCoord G (fade f)) (pt r x) :
    (suspension (TrivialRep G 1)).obj (half V X))) (target V W X).pt

theorem compressFun_of_nonpos (w : W) (v : V) {a : ℝ} (ha : a ≤ 0) (f : ℝ) (x : X) :
    compressFun w v a f x = (target V W X).pt :=
  dirElim_eq _ fun r ↦ (congrArg (fun z ↦ (Smash.mk z (Smash.mk (lineCoord G (fade f)) (pt r x) :
    (suspension (TrivialRep G 1)).obj (half V X)) : target V W X)) (homog_of_nonpos ha w)).trans
      (Smash.mk_left _)

theorem compressFun_of_fade (w : W) (v : V) (a : ℝ) {f : ℝ} (hf : lineCoord G (fade f) = ∞)
    (x : X) : compressFun w v a f x = (target V W X).pt :=
  dirElim_eq _ fun r ↦ (congrArg (fun z ↦ (Smash.mk (homog w a) z : target V W X))
    ((congrArg (fun t ↦ (Smash.mk t (pt r x) : (suspension (TrivialRep G 1)).obj (half V X)))
      hf).trans (Smash.mk_left _))).trans (Smash.mk_right _)

theorem compressFun_of_le (w : W) (v : V) (a : ℝ) {f : ℝ} (hf : f ≤ 1 / 2) (x : X) :
    compressFun w v a f x = (target V W X).pt :=
  compressFun_of_fade w v a (by rw [fade_of_le hf, lineCoord_one]) x

theorem compressFun_of_ge (w : W) (v : V) (a : ℝ) {f : ℝ} (hf : 1 ≤ f) (x : X) :
    compressFun w v a f x = (target V W X).pt :=
  compressFun_of_fade w v a (by rw [fade_of_ge hf, lineCoord_zero]) x

theorem compressFun_pt (w : W) (v : V) (a f : ℝ) :
    compressFun w v a f X.pt = (target V W X).pt :=
  dirElim_eq _ fun r ↦ by
    rw [pt_base]
    exact (congrArg (fun z ↦ (Smash.mk (homog w a) z : target V W X)) (Smash.mk_right _)).trans
      (Smash.mk_right _)

theorem compressFun_smul (g : G) (w : W) (v : V) (a f : ℝ) (x : X) :
    compressFun (g • w) (g • v) a f (g • x) = g • compressFun w v a f x :=
  dirElim_smul g v (fun r ↦ by
    rw [homog_smul]
    refine congrArg (Smash.mk (g • homog w a)) ?_
    exact (congrArg (fun t ↦ (Smash.mk t (g • pt r x) : (suspension (TrivialRep G 1)).obj
      (half V X))) (trivialRep_smul g (lineCoord G (fade f))).symm)) ((target V W X).smul_pt g)

variable (φ : (W × V) ≃ₗ[ℂ] U)

/-- A criterion for homotopies between maps `S^U ∧ X → S^W ∧ S¹ ∧ S(V)⁺ ∧ X` which are given by the
functions `compressFun`. -/
theorem homotopic_of_compressFun (hφ : ∀ (g : G) p, φ (g • p) = g • φ p)
    {f₀ f₁ : (suspension U).obj X ⟶ target V W X} (a f : I × U → ℝ)
    (ha : Continuous a) (hf : Continuous f) (haG : ∀ (g : G) t u, a (t, g • u) = a (t, u))
    (hfG : ∀ (g : G) t u, f (t, g • u) = f (t, u))
    (h₁ : ∀ p : I × U, sndPart φ p.2 ≠ 0 → a p ≤ 0 → fstPart φ p.2 ≠ 0)
    (h₂ : ∀ p : I × U, sndPart φ p.2 = 0 → a p < 0 ∨ f p < 1 / 2)
    (h₃ : ∃ R, ∀ p : I × U, R < U.gauge p.2 → a p ≤ 0 ∨ 1 ≤ f p)
    (h₀ : ∀ (u : U) x, (map f₀).1 (Smash.mk (u : OnePoint U) x) =
      compressFun (fstPart φ u) (sndPart φ u) (a (0, u)) (f (0, u)) x)
    (h₀' : ∀ (u : U) x, (map f₁).1 (Smash.mk (u : OnePoint U) x) =
      compressFun (fstPart φ u) (sndPart φ u) (a (1, u)) (f (1, u)) x) : Homotopic f₀ f₁ := by
  let F : OnePoint U × (I × X) → target V W X := fun p ↦ p.1.elim (target V W X).pt fun u ↦
    compressFun (fstPart φ u) (sndPart φ u) (a (p.2.1, u)) (f (p.2.1, u)) p.2.2
  have hF : Continuous F := by
    refine continuous_extend_const (t := (target V W X).pt) ?_ (fun _ ↦ rfl) fun z ↦ ?_
    · have hu : Continuous fun p : U × (I × X) ↦ (p.2.1, p.1) := by fun_prop
      have hw : Continuous fun p : U × (I × X) ↦ fstPart φ p.1 :=
        (continuous_fstPart φ).comp continuous_fst
      have hv : Continuous fun p : U × (I × X) ↦ sndPart φ p.1 :=
        (continuous_sndPart φ).comp continuous_fst
      refine continuous_dirElim (v := fun p : U × (I × X) ↦ sndPart φ p.1) hv
        (Φ := fun p r ↦ (Smash.mk (homog (fstPart φ p.1) (a (p.2.1, p.1)))
          (Smash.mk (lineCoord G (fade (f (p.2.1, p.1)))) (pt r p.2.2) :
            (suspension (TrivialRep G 1)).obj (half V X)) : target V W X)) ?_
        continuous_const fun p hp ↦ ?_
      · rw [continuousOn_iff_continuous_domRestrict]
        refine continuous_smash_mk (Y := (suspension (TrivialRep G 1)).obj (half V X))
          (continuous_homog
            (w := fun q : {q : (U × (I × X)) × V.Sphere | sndPart φ q.1.1 ≠ 0} ↦
              fstPart φ q.1.1.1) (b := fun q ↦ a (q.1.1.2.1, q.1.1.1))
            (hw.comp (continuous_fst.comp continuous_subtype_val))
            ((ha.comp hu).comp (continuous_fst.comp continuous_subtype_val))
            fun q hq ↦ h₁ _ q.2 hq) ?_
        exact continuous_smash_mk (Y := half V X) (continuous_lineCoord.comp (continuous_fade.comp
          ((hf.comp hu).comp (continuous_fst.comp continuous_subtype_val))))
            (continuous_pt (continuous_snd.comp continuous_subtype_val)
              ((continuous_snd.comp continuous_snd).comp
                (continuous_fst.comp continuous_subtype_val)))
      · rcases h₂ (p.2.1, p.1) hp with h | h
        · filter_upwards [(ha.comp hu).continuousAt.eventually (gt_mem_nhds h)] with p' hp' r
          exact (congrArg (fun z ↦ (Smash.mk z (Smash.mk (lineCoord G (fade (f (p'.2.1, p'.1))))
            (pt r p'.2.2) : (suspension (TrivialRep G 1)).obj (half V X)) : target V W X))
              (homog_of_nonpos (le_of_lt hp') _)).trans (Smash.mk_left _)
        · filter_upwards [(hf.comp hu).continuousAt.eventually (gt_mem_nhds h)] with p' hp' r
          have h5 : lineCoord G (fade (f (p'.2.1, p'.1))) = ∞ := (congrArg _
            (fade_of_le (le_of_lt hp'))).trans lineCoord_one
          exact (congrArg (fun z ↦ (Smash.mk (homog (fstPart φ p'.1) (a (p'.2.1, p'.1))) z :
            target V W X)) ((congrArg (fun t ↦ (Smash.mk t (pt r p'.2.2) :
              (suspension (TrivialRep G 1)).obj (half V X))) h5).trans (Smash.mk_left _))).trans
                (Smash.mk_right _)
    · obtain ⟨R, hR⟩ := h₃
      refine ⟨R, .of_forall fun z' u hu ↦ ?_⟩
      rcases hR (z'.1, u) hu with h | h
      · exact compressFun_of_nonpos _ _ h _ _
      · exact compressFun_of_ge _ _ _ h _
  refine Smash.homotopic_of (target V W X).smul_pt (fun t u x ↦ F (u, (t, x)))
    (hF.comp (by fun_prop : Continuous fun p : I × (OnePoint U × X) ↦ (p.2.1, (p.1, p.2.2))))
    (fun g t u x ↦ ?_) (fun _ _ ↦ rfl) (fun t u ↦ ?_) (fun u x ↦ ?_) fun u x ↦ ?_
  · cases u with
    | infty => exact ((target V W X).smul_pt g).symm
    | coe u =>
      change compressFun (fstPart φ (g • u)) (sndPart φ (g • u)) (a (t, g • u)) (f (t, g • u))
        (g • x) = _
      rw [fstPart_smul hφ, sndPart_smul hφ, haG, hfG, compressFun_smul]
      rfl
  · cases u with
    | infty => rfl
    | coe u => exact compressFun_pt _ _ _ _
  · cases u with
    | infty => exact (congrArg (map f₀).1 (Smash.mk_left _)).trans (map f₀).2 |>.symm
    | coe u => exact (h₀ u x).symm
  · cases u with
    | infty => exact (congrArg (map f₁).1 (Smash.mk_left _)).trans (map f₁).2 |>.symm
    | coe u => exact (h₀' u x).symm

/-- The homotopy `I × S^W → S^W` from the map `w ↦ w / (1 - |w|)`, which sends all `w` with
`|w| ≥ 1` to `∞`, to the identity. -/
def shrinkFun (t : I) (w : OnePoint W) : OnePoint W :=
  w.elim ∞ fun w ↦ homog w ((1 - (t : ℝ)) * (1 - W.gauge w) + t)

omit [TopologicalSpace G] [DiscreteTopology G] in
theorem continuous_shrinkFun : Continuous fun p : OnePoint W × I ↦ shrinkFun p.2 p.1 := by
  have ht : Continuous fun p : W × I ↦ (p.2 : ℝ) := by fun_prop
  refine continuous_homog_extend (w := fun p : W × I ↦ p.1)
    (b := fun p ↦ (1 - (p.2 : ℝ)) * (1 - W.gauge p.1) + p.2) continuous_fst
    (((continuous_const.sub ht).mul (continuous_const.sub
      (W.continuous_gauge.comp continuous_fst))).add ht) (fun p hp h ↦ ?_) (fun _ ↦ rfl)
    (fun _ ↦ rfl) fun t ↦ ⟨1, .of_forall fun t w _ ↦ ?_⟩
  · rw [h, W.gauge_zero] at hp
    linarith
  · refine mul_le_mul_of_nonneg_right ?_ (W.gauge_nonneg w)
    nlinarith [t.2.1, t.2.2, W.gauge_nonneg w]

omit [TopologicalSpace G] [DiscreteTopology G] in
theorem shrinkFun_smul (g : G) (t : I) (w : OnePoint W) :
    shrinkFun t (g • w) = g • shrinkFun t w := by
  cases w with
  | infty => rfl
  | coe w =>
    refine Eq.trans ?_ (homog_smul g w _)
    change homog (g • w) _ = _
    rw [ComplexRep.gauge_smul]

variable (W) in
/-- The map `S^W ∧ Y → S^W ∧ Y`, `w ∧ y ↦ (w / (1 - |w|)) ∧ y`. -/
def shrink (Y : PointedGSpace.{u} G) : (suspension W).obj Y ⟶ (suspension W).obj Y :=
  Smash.desc onePoint_smul_infty Y.smul_pt ((suspension W).obj Y).smul_pt
    (fun w y ↦ Smash.mk (shrinkFun 0 w) y) (continuous_smash_mk (Y := Y)
      (continuous_shrinkFun.comp (continuous_fst.prodMk continuous_const)) continuous_snd)
    (fun g w y ↦ by rw [shrinkFun_smul]; rfl) (fun _ ↦ Smash.mk_left _) fun _ ↦ Smash.mk_right _

omit [TopologicalSpace G] [DiscreteTopology G] in
theorem homotopic_shrink (Y : PointedGSpace.{u} G) : Homotopic (shrink W Y) (𝟙 _) := by
  refine Smash.homotopic_of ((suspension W).obj Y).smul_pt
    (fun t w y ↦ (Smash.mk (shrinkFun t w) y : (suspension W).obj Y))
    (continuous_smash_mk (Y := Y) (continuous_shrinkFun.comp (by fun_prop :
      Continuous fun p : I × (OnePoint W × Y) ↦ (p.2.1, p.1))) (by fun_prop))
    (fun g t w y ↦ by rw [shrinkFun_smul]; rfl) (fun _ _ ↦ Smash.mk_left _)
    (fun _ _ ↦ Smash.mk_right _) (fun _ _ ↦ rfl) fun w y ↦ ?_
  refine congrArg (Smash.mk · y) ?_
  cases w with
  | infty => rfl
  | coe w =>
    change homog w _ = _
    rw [Icc.coe_one, sub_self, zero_mul, zero_add, homog_one]

theorem suspension_boundary_mk (w : W) (v : V) (x : X) :
    (map ((suspension W).map (boundary V X) ≫ shrink W _)).1
      (Smash.mk (w : OnePoint W) (Smash.mk (v : OnePoint V) x)) =
        compressFun w v (1 - W.gauge w) (V.gauge v) x := by
  have h1 : homog w ((1 - ((0 : I) : ℝ)) * (1 - W.gauge w) + (0 : I)) =
      homog w (1 - W.gauge w) := by simp
  refine (congrArg (fun z ↦ (Smash.mk
    (homog w ((1 - ((0 : I) : ℝ)) * (1 - W.gauge w) + (0 : I))) z : target V W X))
      (boundary_mk v x)).trans ?_
  rw [h1]
  refine (apply_dirElim (fun z ↦ (Smash.mk (homog w (1 - W.gauge w)) z : target V W X)) v _
    _).trans ?_
  exact congrArg (dirElim v _) (Smash.mk_right _)

theorem boundary_collapse_mk (hφ : ∀ (g : G) p, φ (g • p) = g • φ p) (u : U) (x : X) :
    (map (boundary U X ≫ (suspension (TrivialRep G 1)).map (collapse X hφ) ≫
      suspensionTwist W (half V X))).1 (Smash.mk (u : OnePoint U) x) =
        compressFun (fstPart φ u) (sndPart φ u) (excess φ u) (U.gauge u) x := by
  let k := map ((suspension (TrivialRep G 1)).map (collapse X hφ) ≫ suspensionTwist W (half V X))
  refine (congrArg k.1 (boundary_mk u x)).trans ?_
  by_cases hu : u = 0
  · rw [compressFun_of_le _ _ _ (by rw [hu, U.gauge_zero]; norm_num)]
    exact (congrArg k.1 (dirElim_of_eq_zero hu _ _)).trans k.2
  refine (congrArg k.1 (dirElim_of_ne hu _ _)).trans ?_
  have hp := inv_pos.2 (gauge_pos hu)
  have h1 : collapseFun φ (dir u hu) x = dirElim (sndPart φ u)
      (fun r ↦ (Smash.mk (homog (fstPart φ u) (excess φ u)) (pt r x) :
        (suspension W).obj (half V X))) ((suspension W).obj (half V X)).pt := by
    have h2 : excess φ (dir u hu).vec = (U.gauge u)⁻¹ * excess φ u := by
      rw [vec_dir, excess, excess, fstPart_real_smul, sndPart_real_smul, gauge_real_smul,
        gauge_real_smul, abs_of_pos hp, mul_sub]
    rw [collapseFun, h2, vec_dir, fstPart_real_smul, homog_real_smul hp, sndPart_real_smul]
    exact dirElim_real_smul hp _ _ _
  let k' : (suspension W).obj (half V X) → target V W X := fun z ↦
    (map (suspensionTwist W (half V X))).1 (Smash.mk (lineCoord G (fade (U.gauge u))) z)
  refine (congrArg k' h1).trans ((apply_dirElim k' _ _ _).trans ?_)
  have h3 : k' ((suspension W).obj (half V X)).pt = (target V W X).pt :=
    (congrArg (map (suspensionTwist W (half V X))).1 (Smash.mk_right _)).trans
      (map (suspensionTwist W (half V X))).2
  rw [h3]
  exact congrArg (dirElim _ · _) (funext fun r ↦ twistMap_mk (half V X).smul_pt _ _ _)

/-- **The maps `S^V ∧ X → S¹ ∧ S(V)⁺ ∧ X` are compatible with the collapse maps.** Let `U ≅ W ⊕ V`.
Up to homotopy and the exchange of `S¹` and `S^W`, the composite
`S^W ∧ S^V ∧ X ≅ S^U ∧ X → S¹ ∧ S(U)⁺ ∧ X → S¹ ∧ S^W ∧ S(V)⁺ ∧ X` is the suspension with `S^W` of
the map `S^V ∧ X → S¹ ∧ S(V)⁺ ∧ X`. -/
theorem boundary_comp_collapse (hφ : ∀ (g : G) p, φ (g • p) = g • φ p) :
    Homotopic ((suspension W).map (boundary V X))
      ((sphereSumMap X.smul_pt (φ.restrictScalars ℝ) hφ :
        (suspension W).obj ((suspension V).obj X) ⟶ (suspension U).obj X) ≫ boundary U X ≫
          (suspension (TrivialRep G 1)).map (collapse X hφ) ≫ suspensionTwist W (half V X)) := by
  let j : (suspension W).obj ((suspension V).obj X) ⟶ (suspension U).obj X :=
    sphereSumMap X.smul_pt (φ.restrictScalars ℝ) hφ
  let j' : (suspension U).obj X ⟶ (suspension W).obj ((suspension V).obj X) :=
    sphereSumInv X.smul_pt (φ.restrictScalars ℝ) hφ
  have hj : j ≫ j' = 𝟙 _ := hom_ext_apply fun z ↦
    (sphereSumHomeomorph X.smul_pt (φ.restrictScalars ℝ)).symm_apply_apply z
  let f := (suspension W).map (boundary V X) ≫ shrink W _
  have h1 : Homotopic ((suspension W).map (boundary V X)) f :=
    (Homotopic.trans (Homotopic.rfl'.comp (homotopic_shrink _)) (.of_eq (Category.comp_id _))).symm
  have h2 : Homotopic (j' ≫ f) (boundary U X ≫
      (suspension (TrivialRep G 1)).map (collapse X hφ) ≫ suspensionTwist W (half V X)) := by
    -- first the coordinate in `S^W` is changed and then the coordinate in `S¹`
    let α : I → ℝ := fun t ↦ min (2 * (t : ℝ)) 1
    let β : I → ℝ := fun t ↦ max (2 * (t : ℝ) - 1) 0
    have hα : Continuous α := by fun_prop
    have hβ : Continuous β := by fun_prop
    have hα0 : ∀ t, 0 ≤ α t := fun t ↦ le_min (mul_nonneg zero_le_two t.2.1) zero_le_one
    have hα1 : ∀ t, α t ≤ 1 := fun t ↦ min_le_right _ _
    have hβ0 : ∀ t, 0 ≤ β t := fun t ↦ le_max_right _ _
    have hβ1 : ∀ t, β t ≤ 1 := fun t ↦ max_le (by linarith [t.2.2]) zero_le_one
    have hαβ : ∀ t, α t = 1 ∨ β t = 0 := fun t ↦ by
      rcases le_total 1 (2 * (t : ℝ)) with h | h
      · exact .inl (min_eq_right h)
      · exact .inr (max_eq_right (by linarith))
    obtain ⟨K, hK1, hK⟩ := exists_gauge_le φ
    have hw : Continuous fun p : I × U ↦ W.gauge (fstPart φ p.2) :=
      W.continuous_gauge.comp ((continuous_fstPart φ).comp continuous_snd)
    have hv : Continuous fun p : I × U ↦ V.gauge (sndPart φ p.2) :=
      V.continuous_gauge.comp ((continuous_sndPart φ).comp continuous_snd)
    have hu : Continuous fun p : I × U ↦ U.gauge p.2 := U.continuous_gauge.comp continuous_snd
    refine homotopic_of_compressFun φ hφ
      (fun p ↦ (1 - α p.1) + α p.1 * V.gauge (sndPart φ p.2) - W.gauge (fstPart φ p.2))
      (fun p ↦ (1 - β p.1) * V.gauge (sndPart φ p.2) + β p.1 * U.gauge p.2)
      (by fun_prop) (by fun_prop) (fun g t u ↦ ?_) (fun g t u ↦ ?_) (fun ⟨t, u⟩ h h' hw0 ↦ ?_)
      (fun ⟨t, u⟩ h ↦ ?_) ⟨K, fun ⟨t, u⟩ hR ↦ ?_⟩ (fun u x ↦ ?_) fun u x ↦ ?_
    · simp only [fstPart_smul hφ, sndPart_smul hφ, ComplexRep.gauge_smul]
    · simp only [sndPart_smul hφ, ComplexRep.gauge_smul]
    · dsimp only at h h' hw0
      rw [hw0, W.gauge_zero, sub_zero] at h'
      have := gauge_pos h
      rcases (hα0 t).eq_or_lt with h0 | h0
      · rw [← h0] at h'
        norm_num at h'
      · nlinarith [hα1 t, mul_pos h0 this]
    · dsimp only at h ⊢
      rw [h, V.gauge_zero, mul_zero, mul_zero, add_zero, zero_add]
      rcases hαβ t with h0 | h0
      · by_cases hw0 : fstPart φ u = 0
        · right
          rw [eq_zero_of_parts φ hw0 h, U.gauge_zero, mul_zero]
          norm_num
        · left
          rw [h0]
          linarith [gauge_pos hw0]
      · right
        rw [h0, zero_mul]
        norm_num
    · dsimp only at hR ⊢
      by_contra hcon
      obtain ⟨h3, h4⟩ := not_or.1 hcon
      rw [not_le] at h3 h4
      have h5 := hK u
      have h6 := V.gauge_nonneg (sndPart φ u)
      have h7 : K < K * max (W.gauge (fstPart φ u)) (V.gauge (sndPart φ u)) := hR.trans_le h5
      have h8 : 1 < max (W.gauge (fstPart φ u)) (V.gauge (sndPart φ u)) := by
        by_contra h9
        nlinarith [not_lt.1 h9]
      rcases hαβ t with h0 | h0
      · rw [h0, sub_self, zero_add, one_mul, sub_pos] at h3
        rw [max_eq_right h3.le] at h8
        nlinarith [mul_nonneg (sub_nonneg.2 (hβ1 t)) (sub_nonneg.2 h8.le),
          mul_nonneg (hβ0 t) (sub_nonneg.2 (hK1.trans hR.le))]
      · rw [h0, sub_zero, one_mul, zero_mul, add_zero] at h4
        have h9 : W.gauge (fstPart φ u) < 1 := by
          nlinarith [mul_nonneg (hα0 t) (sub_nonneg.2 h4.le)]
        exact absurd h8 (max_lt h9 h4).not_gt
    · have h3 : (map j').1 (Smash.mk (u : OnePoint U) x) =
          Smash.mk (fstPart φ u : OnePoint W) (Smash.mk (sndPart φ u : OnePoint V) x) := by
        refine (sphereSumHomeomorph X.smul_pt (φ.restrictScalars ℝ)).symm_apply_eq.2 ?_
        refine Eq.trans ?_ (sphereSumHomeomorph_mk X.smul_pt (φ.restrictScalars ℝ) _ _ x).symm
        exact congrArg (fun z : U ↦ (Smash.mk (z : OnePoint U) x : (suspension U).obj X))
          (φ.apply_symm_apply u).symm
      refine (congrArg (map f).1 h3).trans ((suspension_boundary_mk _ _ x).trans ?_)
      simp [α, β]
    · refine (boundary_collapse_mk φ hφ u x).trans ?_
      have h3 : α 1 = 1 := min_eq_right (by norm_num)
      have h4 : β 1 = 1 := (max_eq_left (by norm_num)).trans (by norm_num)
      simp only [h3, h4, excess, sub_self, zero_add, one_mul, zero_mul]
  refine h1.trans (Homotopic.trans (.of_eq ?_) (Homotopic.rfl'.comp h2))
  rw [← Category.assoc]
  exact (Category.id_comp f).symm.trans (congrArg (· ≫ f) hj.symm)

end Boundary

end SphereCofibre

end TopComb
