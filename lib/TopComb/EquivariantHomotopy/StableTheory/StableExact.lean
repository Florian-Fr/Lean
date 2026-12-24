module

public import TopComb.EquivariantHomotopy.StableTheory.MappingCone
public import TopComb.EquivariantHomotopy.StableTheory.StableHom

/-!
# The exact sequences of a mapping cone in stable equivariant homotopy

Let `f : X → Y` be a pointed `G`-map with mapping cone `C(f)` and let `A` be a pointed `G`-space.
The sequences of abelian groups

* `ω_nᴳ(A; X) → ω_nᴳ(A; Y) → ω_nᴳ(A; C(f))` (`TopComb.graded_exact_right`),
* `ω_nᴳ(C(f); A) → ω_nᴳ(Y; A) → ω_nᴳ(X; A)` (`TopComb.graded_exact_left`)

are exact for each integer `n`. This is Proposition (6.3) of T. tom Dieck, *Transformation Groups*,
de Gruyter, 1987, p. 142, for the spectrum of spheres.

The second sequence is exact already for the homotopy sets `[S^V ∧ -, B]⁰_G`: a null-homotopy of
`h (S^V ∧ f)` extends `h` over `S^V ∧ C(f)`. For the first sequence let `h : S^V ∧ A → S^V ∧ Y` and
let `H` be a null-homotopy of the composite of `h` with `P(f) : Y → C(f)`. With the map
`q : C(f) → S¹ ∧ X` which collapses `Y`, the maps `q H_u` form a map
`k : S^V ∧ S¹ ∧ A → S^V ∧ S¹ ∧ X`, and the suspension of `h` is homotopic to `(S¹ ∧ f) k`. The
homotopy uses the maps `r_s : C(f) → S¹ ∧ Y`, `r_s[x, t] = (1 - s) t ∧ f(x)`,
`r_s(y) = (1 - s) ∧ y`. Since the suspension map is an isomorphism, the class of `h` is in the image
of `f`.
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval OnePoint TauCeti

namespace TopComb

variable {G : Type*} [Group G]

/-! ### Maps out of `S¹ ∧ Z` -/

section Line

omit [Group G] in
/-- For each space `Z` the map `[0, 1] × Z → S¹ × Z` is a quotient map. -/
theorem isQuotientMap_lineCoord_prod (Z : Type*) [TopologicalSpace Z] :
    IsQuotientMap (Prod.map (lineCoord G) (id : Z → Z)) := by
  have h : IsProperMap (lineCoord G) := continuous_lineCoord.isProperMap
  have h2 : IsProperMap (Prod.map (lineCoord G) (id : Z → Z)) := h.prodMap isProperMap_id
  exact h2.isClosedMap.isQuotientMap h2.continuous
    (lineCoord_surjective.prodMap Function.surjective_id)

variable {Z B : Type*} [TopologicalSpace Z] [MulAction G Z] {z₀ : Z} [TopologicalSpace B]
  [MulAction G B] {b₀ : B}

/-- The function on `S¹ × Z` given by a function on `[0, 1] × Z`. -/
def lineDescFun (F : I → Z → B) (s : OnePoint (TrivialRep G 1)) (z : Z) : B :=
  (isCollapse_lineCoord G).desc (fun t ↦ F t z) s

omit [TopologicalSpace Z] [MulAction G Z] [TopologicalSpace B] [MulAction G B] in
omit [Group G] in
theorem lineDescFun_lineCoord {F : I → Z → B} (h0 : ∀ z, F 0 z = b₀) (h1 : ∀ z, F 1 z = b₀) (t : I)
    (z : Z) : lineDescFun F (lineCoord G t) z = F t z := by
  refine (isCollapse_lineCoord G).desc_apply (c₀ := b₀) (fun t ht ↦ ?_) t
  rcases notMem_openInterval.1 ht with rfl | rfl
  exacts [h0 z, h1 z]

omit [MulAction G Z] [MulAction G B] in
omit [Group G] in
theorem continuous_lineDescFun {T : Type*} [TopologicalSpace T] {F : T → I → Z → B}
    (hF : Continuous fun p : T × (I × Z) ↦ F p.1 p.2.1 p.2.2) (h0 : ∀ a z, F a 0 z = b₀)
    (h1 : ∀ a z, F a 1 z = b₀) : Continuous fun p : T × (OnePoint (TrivialRep G 1) × Z) ↦
      lineDescFun (F p.1) p.2.1 p.2.2 := by
  have h : Continuous fun p : OnePoint (TrivialRep G 1) × (T × Z) ↦
      lineDescFun (F p.2.1) p.1 p.2.2 := by
    rw [(isQuotientMap_lineCoord_prod (T × Z)).continuous_iff]
    refine (hF.comp ((continuous_fst.comp continuous_snd).prodMk
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))).congr fun p ↦ ?_
    exact (lineDescFun_lineCoord (h0 p.2.1) (h1 p.2.1) p.1 p.2.2).symm
  exact h.comp ((continuous_fst.comp continuous_snd).prodMk
    (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))

variable (hz₀ : ∀ g : G, g • z₀ = z₀) (hb₀ : ∀ g : G, g • b₀ = b₀)

/-- **The pointed `G`-map `S¹ ∧ Z → B` of a loop of `G`-maps `F_t : Z → B`**, `0 ≤ t ≤ 1`, which
are constant for `t = 0` and `t = 1`. -/
def lineDesc (F : I → Z → B) (hF : Continuous fun p : I × Z ↦ F p.1 p.2)
    (hG : ∀ (g : G) t z, F t (g • z) = g • F t z) (h0 : ∀ z, F 0 z = b₀) (h1 : ∀ z, F 1 z = b₀)
    (hz : ∀ t, F t z₀ = b₀) :
    PointedEquivariantMap G (RepSuspension G (TrivialRep G 1) hz₀) B Smash.base b₀ :=
  Smash.desc onePoint_smul_infty hz₀ hb₀ (lineDescFun F)
    ((continuous_lineDescFun (T := Unit) (F := fun _ ↦ F) (hF.comp continuous_snd) (fun _ ↦ h0)
      fun _ ↦ h1).comp (continuous_const.prodMk continuous_id : Continuous fun p ↦ ((), p)))
    (fun g s z ↦ by
      obtain ⟨t, rfl⟩ := lineCoord_surjective s
      rw [trivialRep_smul, lineDescFun_lineCoord h0 h1, lineDescFun_lineCoord h0 h1, hG])
    (fun z ↦ by rw [← lineCoord_zero (G := G), lineDescFun_lineCoord h0 h1, h0])
    fun s ↦ by
      obtain ⟨t, rfl⟩ := lineCoord_surjective s
      rw [lineDescFun_lineCoord h0 h1, hz]

theorem lineDesc_mk (F : I → Z → B) (hF hG) (h0 : ∀ z, F 0 z = b₀) (h1 : ∀ z, F 1 z = b₀) (hz)
    (t : I) (z : Z) : (lineDesc hz₀ hb₀ F hF hG h0 h1 hz).1 (Smash.mk (lineCoord G t) z) = F t z :=
  lineDescFun_lineCoord h0 h1 t z

variable {hz₀}

include hb₀ in
/-- Two pointed `G`-maps on `S¹ ∧ Z` are homotopic if there is a suitable homotopy on
`[0, 1] × Z`. -/
theorem line_homotopic_of
    {f₀ f₁ : PointedEquivariantMap G (RepSuspension G (TrivialRep G 1) hz₀) B Smash.base b₀}
    (K : I → I → Z → B) (hK : Continuous fun p : I × (I × Z) ↦ K p.1 p.2.1 p.2.2)
    (hG : ∀ (g : G) a t z, K a t (g • z) = g • K a t z) (h0 : ∀ a z, K a 0 z = b₀)
    (h1 : ∀ a z, K a 1 z = b₀) (hz : ∀ a t, K a t z₀ = b₀)
    (hl : ∀ t z, K 0 t z = f₀.1 (Smash.mk (lineCoord G t) z))
    (hr : ∀ t z, K 1 t z = f₁.1 (Smash.mk (lineCoord G t) z)) :
    PointedEquivariantHomotopic f₀ f₁ := by
  refine Smash.homotopic_of hb₀ (fun a ↦ lineDescFun (K a)) (continuous_lineDescFun hK h0 h1)
    ?_ ?_ ?_ ?_ ?_
  · intro g a s z
    obtain ⟨t, rfl⟩ := lineCoord_surjective s
    rw [trivialRep_smul, lineDescFun_lineCoord (h0 a) (h1 a), lineDescFun_lineCoord (h0 a) (h1 a),
      hG]
  · intro a z
    rw [← lineCoord_zero (G := G), lineDescFun_lineCoord (h0 a) (h1 a), h0]
  · intro a s
    obtain ⟨t, rfl⟩ := lineCoord_surjective s
    rw [lineDescFun_lineCoord (h0 a) (h1 a), hz]
  · intro s z
    obtain ⟨t, rfl⟩ := lineCoord_surjective s
    rw [lineDescFun_lineCoord (h0 0) (h1 0), hl]
  · intro s z
    obtain ⟨t, rfl⟩ := lineCoord_surjective s
    rw [lineDescFun_lineCoord (h0 1) (h1 1), hr]

end Line

/-- Each point of `S ∧ X` is of the form `s ∧ x`. -/
@[elab_as_elim]
theorem Smash.mk_induction {S Z : Type*} [MulAction G S] {s₀ : S}
    {hs₀ : ∀ g : G, g • s₀ = s₀} [MulAction G Z] {z₀ : Z} {hz₀ : ∀ g : G, g • z₀ = z₀}
    {p : Smash hs₀ hz₀ → Prop} (h : ∀ s z, p (Smash.mk s z)) (w) : p w := by
  induction w using Collapse.induction with
  | hmk w => exact h w.1 w.2
  | hpt => exact (congrArg p (Smash.mk_left z₀)).mp (h s₀ z₀)

section Factor

/-- If `S k ≃ e t` and `t t' = id`, then `S (k t') ≃ e`. -/
theorem homotopic_of_comp_inverse {Z Z' B D : Type*} [TopologicalSpace Z] [MulAction G Z] {z₀ : Z}
    [TopologicalSpace Z'] [MulAction G Z'] {z₀' : Z'} [TopologicalSpace B] [MulAction G B] {b₀ : B}
    [TopologicalSpace D] [MulAction G D] {d₀ : D} {S : PointedEquivariantMap G D B d₀ b₀}
    {k : PointedEquivariantMap G Z D z₀ d₀} {e : PointedEquivariantMap G Z' B z₀' b₀}
    {t : PointedEquivariantMap G Z Z' z₀ z₀'} {t' : PointedEquivariantMap G Z' Z z₀' z₀}
    (h : PointedEquivariantHomotopic (S.comp k) (e.comp t)) (ht : t.comp t' = .id G z₀') :
    PointedEquivariantHomotopic (S.comp (k.comp t')) e := by
  have h1 : (e.comp t).comp t' = e := Subtype.ext (EquivariantMap.ext fun z ↦
    congrArg (fun r : PointedEquivariantMap G Z' Z' z₀' z₀' ↦ e.1 (r.1 z)) ht)
  exact h1 ▸ h.comp (.refl t')

variable {Z W B D : Type*} [TopologicalSpace Z] [MulAction G Z] {z₀ : Z} [TopologicalSpace W]
  [MulAction G W] {w₀ : W} [TopologicalSpace B] [MulAction G B] {b₀ : B} [TopologicalSpace D]
  [MulAction G D] {d₀ : D} (hz₀ : ∀ g : G, g • z₀ = z₀)

/-- The homotopy used for the first exact sequence, in general form. Let `H_t : Z → W` be a
homotopy starting at the constant map, let `Q : W → D` be a map which is constant on the image of
`H_1`, and let `R_s : W → B` be a homotopy from `S Q` to the constant map, for a map `S : D → B`.
Then the map `S¹ ∧ Z → B` given by the loop `s ↦ R_{1-s} H_1` factors through `S` up to
homotopy. -/
theorem exists_factor (hb₀ : ∀ g : G, g • b₀ = b₀) (hd₀ : ∀ g : G, g • d₀ = d₀) (H : I × Z → W)
    (hH : Continuous H) (hHG : ∀ (g : G) t z, H (t, g • z) = g • H (t, z))
    (hH0 : ∀ z, H (0, z) = w₀) (hHz : ∀ t, H (t, z₀) = w₀) (Q : PointedEquivariantMap G W D w₀ d₀)
    (hQ : ∀ z, Q.1 (H (1, z)) = d₀) (S : PointedEquivariantMap G D B d₀ b₀)
    (R : I → PointedEquivariantMap G W B w₀ b₀) (hR : Continuous fun p : I × W ↦ (R p.1).1 p.2)
    (hR0 : ∀ w, (R 0).1 w = S.1 (Q.1 w)) (hR1 : ∀ w, (R 1).1 w = b₀)
    (e : PointedEquivariantMap G (RepSuspension G (TrivialRep G 1) hz₀) B Smash.base b₀)
    (he : ∀ t z, (R (σ t)).1 (H (1, z)) = e.1 (Smash.mk (lineCoord G t) z)) :
    ∃ k : PointedEquivariantMap G (RepSuspension G (TrivialRep G 1) hz₀) D Smash.base d₀,
      PointedEquivariantHomotopic (S.comp k) e := by
  refine ⟨lineDesc hz₀ hd₀ (fun u z ↦ Q.1 (H (u, z))) (Q.1.continuous.comp hH)
    (fun g u z ↦ (congrArg Q.1 (hHG g u z)).trans (Q.1.map_smul g _))
    (fun z ↦ (congrArg Q.1 (hH0 z)).trans Q.2) hQ fun u ↦ (congrArg Q.1 (hHz u)).trans Q.2, ?_⟩
  refine line_homotopic_of hb₀
    (fun a u z ↦ (R (σ u * firstHalf a)).1 (H (σ (σ u * σ (secondHalf a)), z)))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact hR.comp (((continuous_symm.comp (continuous_fst.comp continuous_snd)).mul
      (firstHalf.continuous.comp continuous_fst)).prodMk (hH.comp
        ((continuous_symm.comp ((continuous_symm.comp (continuous_fst.comp continuous_snd)).mul
          (continuous_symm.comp (secondHalf.continuous.comp continuous_fst)))).prodMk
            (continuous_snd.comp continuous_snd))))
  · exact fun g a u z ↦ (congrArg (R _).1 (hHG g _ z)).trans ((R _).1.map_smul g _)
  · intro a z
    rw [symm_zero, one_mul, one_mul, symm_symm]
    rcases le_total (2 * (a : ℝ)) 1 with ha | ha
    · rw [secondHalf_of_le ha, hH0, (R _).2]
    · rw [firstHalf_of_le ha, hR1]
  · intro a z
    rw [symm_one, zero_mul, zero_mul, symm_zero, hR0, hQ, S.2]
  · exact fun a u ↦ (congrArg (R _).1 (hHz _)).trans (R _).2
  · intro u z
    rw [firstHalf_zero, secondHalf_zero, mul_zero, symm_zero, mul_one, symm_symm, hR0]
    exact congrArg S.1 (lineDesc_mk hz₀ hd₀ (fun u z ↦ Q.1 (H (u, z))) _ _ _ _ _ u z).symm
  · intro u z
    rw [firstHalf_one, secondHalf_one, mul_one, symm_one, mul_zero, symm_zero, he]

/-- The factorization `exists_factor` for a null-homotopy of a composite `P h`. -/
theorem exists_factor_of_homotopic {Y : Type*} [TopologicalSpace Y] [MulAction G Y] {y₀ : Y}
    (hb₀ : ∀ g : G, g • b₀ = b₀) (hd₀ : ∀ g : G, g • d₀ = d₀) (hw₀ : ∀ g : G, g • w₀ = w₀)
    {P : PointedEquivariantMap G Y W y₀ w₀} {h : PointedEquivariantMap G Z Y z₀ y₀}
    (hP : PointedEquivariantHomotopic (P.comp h) (.const z₀ hw₀))
    {Q : PointedEquivariantMap G W D w₀ d₀} (hQ : ∀ y, Q.1 (P.1 y) = d₀)
    {S : PointedEquivariantMap G D B d₀ b₀} {R : I → PointedEquivariantMap G W B w₀ b₀}
    (hR : Continuous fun p : I × W ↦ (R p.1).1 p.2) (hR0 : R 0 = S.comp Q)
    (hR1 : ∀ w, (R 1).1 w = b₀)
    {e : PointedEquivariantMap G (RepSuspension G (TrivialRep G 1) hz₀) B Smash.base b₀}
    (he : ∀ t z, (R (σ t)).1 (P.1 (h.1 z)) = e.1 (Smash.mk (lineCoord G t) z)) :
    ∃ k : PointedEquivariantMap G (RepSuspension G (TrivialRep G 1) hz₀) D Smash.base d₀,
      PointedEquivariantHomotopic (S.comp k) e := by
  obtain ⟨H, hH⟩ := hP.symm
  exact exists_factor hz₀ hb₀ hd₀ H H.continuous (fun g t z ↦ H.map_smul t g z) H.apply_zero hH Q
    (fun z ↦ (congrArg Q.1 (H.apply_one z)).trans (hQ _)) S R hR
    (fun w ↦ congrArg (fun r : PointedEquivariantMap G W B w₀ b₀ ↦ r.1 w) hR0) hR1 e
    fun t z ↦ (congrArg (R _).1 (H.apply_one z)).trans (he t z)

end Factor

/-! ### The exchange of `S^A` and `S^V` -/

section Twist

variable {X Y : Type*} [TopologicalSpace X] [MulAction G X] {x₀ : X}
  (hx₀ : ∀ g : G, g • x₀ = x₀) [TopologicalSpace Y] [MulAction G Y] {y₀ : Y}
  (hy₀ : ∀ g : G, g • y₀ = y₀) (A V : Type*)
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup A]
  [NormedSpace ℝ A] [FiniteDimensional ℝ A] [DistribMulAction G V] [DistribMulAction G A]

/-- **The exchange** `T : S^A ∧ S^V ∧ X → S^V ∧ S^A ∧ X`, `a ∧ v ∧ x ↦ v ∧ a ∧ x`. -/
def twistMap : PointedEquivariantMap G (RepSuspension G A (suspBase V hx₀))
    (RepSuspension G V (suspBase A hx₀)) Smash.base Smash.base :=
  (assocInv hx₀).comp (sphereSumMap hx₀ (swapIso V A ℝ) fun _ _ ↦ rfl)

variable {A V}

theorem twistMap_coe (a : A) (z : RepSuspension G V hx₀) :
    (twistMap hx₀ A V).1 (Smash.mk (a : OnePoint A) z) = insertPoint hx₀ a z := rfl

theorem twistMap_mk (a : OnePoint A) (v : OnePoint V) (x : X) :
    (twistMap hx₀ A V).1 (Smash.mk a (Smash.mk v x)) = Smash.mk v (Smash.mk a x) := by
  cases a with
  | infty =>
    rw [Smash.mk_left, (twistMap hx₀ A V).2, Smash.mk_left, Smash.mk_right]
  | coe a => rw [twistMap_coe, insertPoint_mk_onePoint]

theorem twistMap_comp_twistMap :
    (twistMap hx₀ A V).comp (twistMap hx₀ V A) = .id G Smash.base := by
  refine Smash.map_ext fun v z ↦ ?_
  induction z using Smash.mk_induction with
  | h a x =>
    exact (congrArg (twistMap hx₀ A V).1 (twistMap_mk hx₀ v a x)).trans (twistMap_mk hx₀ a v x)

variable {hx₀ hy₀}

theorem suspendMap_twistMap (f : PointedEquivariantMap G (RepSuspension G V hx₀)
    (RepSuspension G V hy₀) Smash.base Smash.base) (a : OnePoint A) (z : RepSuspension G V hx₀) :
    (suspendMap A f).1 ((twistMap hx₀ A V).1 (Smash.mk a z)) =
      (twistMap hy₀ A V).1 (Smash.mk a (f.1 z)) := by
  cases a with
  | infty =>
    rw [Smash.mk_left, (twistMap hx₀ A V).2, (suspendMap A f).2, Smash.mk_left,
      (twistMap hy₀ A V).2]
  | coe a => exact suspendMap_insertPoint f a z

end Twist

/-! ### Exactness in the second variable -/

section Right

variable {A X Y : Type*} [TopologicalSpace A] [MulAction G A] {a₀ : A}
  {ha₀ : ∀ g : G, g • a₀ = a₀} [TopologicalSpace X] [MulAction G X] {x₀ : X}
  (hx₀ : ∀ g : G, g • x₀ = x₀) [TopologicalSpace Y] [MulAction G Y] {y₀ : Y}
  (hy₀ : ∀ g : G, g • y₀ = y₀) (f : PointedEquivariantMap G X Y x₀ y₀)

namespace MappingCone

/-- The map `r_s : C(f) → S¹ ∧ Y`, `r_s[x, t] = (1 - s) t ∧ f(x)`, `r_s(y) = (1 - s) ∧ y`. -/
def coneShift (s : I) : PointedEquivariantMap G (MappingCone hx₀ f)
    (RepSuspension G (TrivialRep G 1) hy₀) (base hx₀ f) Smash.base :=
  desc hx₀ f (fun x t ↦ Smash.mk (lineCoord G (σ s * t)) (f.1 x))
    (fun y ↦ Smash.mk (lineCoord G (σ s)) y)
    (fun x ↦ by rw [mul_zero, lineCoord_zero, Smash.mk_left, Smash.mk_right])
    (fun t ↦ by rw [f.2, Smash.mk_right, Smash.mk_right]) (fun x ↦ by rw [mul_one])
    (Collapse.continuous_mk.comp ((continuous_lineCoord.comp (continuous_const.mul
      continuous_snd)).prodMk (f.1.continuous.comp continuous_fst)))
    (Collapse.continuous_mk.comp (continuous_const.prodMk continuous_id))
    (fun g x t ↦ (congrArg (Smash.mk _) (f.1.map_smul g x)).trans
      (congrArg (Smash.mk · (g • f.1 x)) (trivialRep_smul g _).symm))
    (fun g y ↦ congrArg (Smash.mk · (g • y)) (trivialRep_smul g _).symm) (Smash.mk_right _)

theorem coneShift_cone (s t : I) (x : X) : (coneShift hx₀ hy₀ f s).1 (cone hx₀ f x t) =
    Smash.mk (lineCoord G (σ s * t)) (f.1 x) := rfl

theorem coneShift_incl (s : I) (y : Y) : (coneShift hx₀ hy₀ f s).1 ((incl hx₀ f).1 y) =
    Smash.mk (lineCoord G (σ s)) y := rfl

theorem coneShift_one : coneShift hx₀ hy₀ f 1 = .const _ Smash.smul_base := by
  refine Subtype.ext (EquivariantMap.ext fun z ↦ ?_)
  induction z using MappingCone.induction with
  | hcone x t => rw [coneShift_cone, symm_one, zero_mul, lineCoord_zero, Smash.mk_left]; rfl
  | hincl y => rw [coneShift_incl, symm_one, lineCoord_zero, Smash.mk_left]; rfl

theorem continuous_coneShift :
    Continuous fun p : I × MappingCone hx₀ f ↦ (coneShift hx₀ hy₀ f p.1).1 p.2 :=
  (continuous_prod_iff hx₀ f).2
    ⟨Collapse.continuous_mk.comp ((continuous_lineCoord.comp ((continuous_symm.comp
      continuous_fst).mul (continuous_snd.comp continuous_snd))).prodMk
        (f.1.continuous.comp (continuous_fst.comp continuous_snd))),
      Collapse.continuous_mk.comp ((continuous_lineCoord.comp (continuous_symm.comp
        continuous_fst)).prodMk continuous_snd)⟩

/-- The map `q : C(f) → S¹ ∧ X` which collapses `Y`, `q[x, t] = t ∧ x`. -/
def coneCollapse : PointedEquivariantMap G (MappingCone hx₀ f)
    (RepSuspension G (TrivialRep G 1) hx₀) (base hx₀ f) Smash.base :=
  desc hx₀ f (fun x t ↦ Smash.mk (lineCoord G t) x) (fun _ ↦ Smash.base)
    (fun x ↦ by rw [lineCoord_zero, Smash.mk_left]) (fun t ↦ Smash.mk_right _)
    (fun x ↦ by rw [lineCoord_one, Smash.mk_left])
    (Collapse.continuous_mk.comp ((continuous_lineCoord.comp continuous_snd).prodMk
      continuous_fst)) continuous_const
    (fun g x t ↦ congrArg (Smash.mk · (g • x)) (trivialRep_smul g _).symm)
    (fun g _ ↦ (Smash.smul_base g).symm) rfl

theorem coneCollapse_cone (t : I) (x : X) : (coneCollapse hx₀ f).1 (cone hx₀ f x t) =
    Smash.mk (lineCoord G t) x := rfl

theorem coneCollapse_incl (y : Y) :
    (coneCollapse hx₀ f).1 ((incl hx₀ f).1 y) = Smash.base := rfl

theorem coneShift_zero : coneShift hx₀ hy₀ f 0 =
    (repSmashMap hx₀ hy₀ (TrivialRep G 1) f).comp (coneCollapse hx₀ f) := by
  refine Subtype.ext (EquivariantMap.ext fun z ↦ ?_)
  induction z using MappingCone.induction with
  | hcone x t => rw [coneShift_cone, symm_zero, one_mul]; rfl
  | hincl y =>
    rw [coneShift_incl, symm_zero, lineCoord_one, Smash.mk_left]
    exact ((congrArg _ (coneCollapse_incl hx₀ f y)).trans
      (repSmashMap hx₀ hy₀ (TrivialRep G 1) f).2).symm

end MappingCone

open MappingCone

/-- A function on `W × (S ∧ X)`, for a locally compact space `W`, is continuous if it is so on
`W × S × X`. -/
theorem Smash.continuous_prod {S Z W C : Type*} [TopologicalSpace S] [MulAction G S] {s₀ : S}
    {hs₀ : ∀ g : G, g • s₀ = s₀} [TopologicalSpace Z] [MulAction G Z] {z₀ : Z}
    {hz₀ : ∀ g : G, g • z₀ = z₀} [TopologicalSpace W] [LocallyCompactSpace W] [TopologicalSpace C]
    {F : W × Smash hs₀ hz₀ → C}
    (hF : Continuous fun p : W × (S × Z) ↦ F (p.1, Smash.mk p.2.1 p.2.2)) : Continuous F := by
  refine AdjunctionSpace.continuous_prod_iff.2 ⟨hF, ?_⟩
  refine (hF.comp (continuous_fst.prodMk (continuous_const (y := (s₀, z₀))) :
    Continuous fun p : W × PUnit ↦ (p.1, (s₀, z₀)))).congr fun p ↦ ?_
  exact congrArg (fun z ↦ F (p.1, z)) (Smash.mk_left z₀)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [DistribMulAction G V]

/-- The maps `S^V ∧ r_s` of a continuous family `r_s` depend continuously on `s`. -/
theorem continuous_repSmashMap_family {V Z Z' : Type*} [NormedAddCommGroup V]
    [DistribMulAction G V] [TopologicalSpace Z] [MulAction G Z] {z₀ : Z}
    {hz₀ : ∀ g : G, g • z₀ = z₀} [TopologicalSpace Z'] [MulAction G Z'] {z₀' : Z'}
    {hz₀' : ∀ g : G, g • z₀' = z₀'} {r : I → PointedEquivariantMap G Z Z' z₀ z₀'}
    (hr : Continuous fun p : I × Z ↦ (r p.1).1 p.2) :
    Continuous fun p : I × RepSuspension G V hz₀ ↦ (repSmashMap hz₀ hz₀' V (r p.1)).1 p.2 := by
  refine Smash.continuous_prod ?_
  have h : Continuous fun p : I × (OnePoint V × Z) ↦ (p.2.1, (r p.1).1 p.2.2) :=
    (continuous_fst.comp continuous_snd).prodMk
      (hr.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
  exact Collapse.continuous_mk.comp h

variable (V) in
/-- The map `S^V ∧ r_s : S^V ∧ C(f) → S^V ∧ S¹ ∧ Y`. -/
def smashShift (s : I) : PointedEquivariantMap G (RepSuspension G V (smul_base hx₀ f))
    (RepSuspension G V (suspBase (TrivialRep G 1) hy₀)) Smash.base Smash.base :=
  repSmashMap (smul_base hx₀ f) (suspBase (TrivialRep G 1) hy₀) V (coneShift hx₀ hy₀ f s)

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
theorem continuous_smashShift : Continuous fun p : I × RepSuspension G V (smul_base hx₀ f) ↦
    (smashShift hx₀ hy₀ f V p.1).1 p.2 :=
  continuous_repSmashMap_family (continuous_coneShift hx₀ hy₀ f)

variable (V) in
/-- The map `S^V ∧ q : S^V ∧ C(f) → S^V ∧ S¹ ∧ X`. -/
def smashCollapse : PointedEquivariantMap G (RepSuspension G V (smul_base hx₀ f))
    (RepSuspension G V (suspBase (TrivialRep G 1) hx₀)) Smash.base Smash.base :=
  repSmashMap (smul_base hx₀ f) (suspBase (TrivialRep G 1) hx₀) V (coneCollapse hx₀ f)

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
theorem smashShift_zero : smashShift hx₀ hy₀ f V 0 =
    (repSmashMap (suspBase (TrivialRep G 1) hx₀) (suspBase (TrivialRep G 1) hy₀) V
      (repSmashMap hx₀ hy₀ (TrivialRep G 1) f)).comp (smashCollapse hx₀ f V) :=
  (congrArg (repSmashMap _ _ V) (coneShift_zero hx₀ hy₀ f)).trans
    (repSmashMap_comp (hx₀' := suspBase (TrivialRep G 1) hx₀) _ _)

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
theorem smashShift_one (z) : (smashShift hx₀ hy₀ f V 1).1 z = Smash.base :=
  congrArg (fun r : PointedEquivariantMap G _ _ _ _ ↦ r.1 z)
    ((congrArg (repSmashMap _ _ V) (coneShift_one hx₀ hy₀ f)).trans repSmashMap_const)

/-- On `S^V ∧ Y` the map `S^V ∧ r_s` inserts the coordinate `1 - s`. -/
theorem smashShift_incl (s : I) (z : RepSuspension G V hy₀) : (smashShift hx₀ hy₀ f V s).1
    ((repSmashMap hy₀ (smul_base hx₀ f) V (incl hx₀ f)).1 z) =
      (twistMap hy₀ (TrivialRep G 1) V).1 (Smash.mk (lineCoord G (σ s)) z) := by
  induction z using RepSuspension.induction with
  | hbase => rw [(repSmashMap hy₀ (smul_base hx₀ f) V (incl hx₀ f)).2,
      (smashShift hx₀ hy₀ f V s).2, Smash.mk_right, (twistMap hy₀ (TrivialRep G 1) V).2]
  | hmk v y => rw [twistMap_mk]; rfl

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
theorem smashCollapse_incl (z : RepSuspension G V hy₀) : (smashCollapse hx₀ f V).1
    ((repSmashMap hy₀ (smul_base hx₀ f) V (incl hx₀ f)).1 z) = Smash.base := by
  induction z using RepSuspension.induction with
  | hbase => rw [(repSmashMap hy₀ (smul_base hx₀ f) V (incl hx₀ f)).2, (smashCollapse hx₀ f V).2]
  | hmk v y => exact Smash.mk_right _

variable {hx₀ hy₀}

/-- **Lifting after one suspension**: if the composite of `h : S^V ∧ A → S^V ∧ Y` with
`S^V ∧ P(f)` is null-homotopic, then the suspension of `h` factors up to homotopy through
`S^V ∧ S¹ ∧ f`. -/
theorem exists_suspendMap_homotopic (h : PointedEquivariantMap G (RepSuspension G V ha₀)
      (RepSuspension G V hy₀) Smash.base Smash.base)
    (hf : PointedEquivariantHomotopic
      ((repSmashMap hy₀ (smul_base hx₀ f) V (incl hx₀ f)).comp h)
      (.const Smash.base Smash.smul_base)) :
    ∃ k : PointedEquivariantMap G (RepSuspension G V (suspBase (TrivialRep G 1) ha₀))
        (RepSuspension G V (suspBase (TrivialRep G 1) hx₀)) Smash.base Smash.base,
      PointedEquivariantHomotopic ((repSmashMap (suspBase (TrivialRep G 1) hx₀)
        (suspBase (TrivialRep G 1) hy₀) V (repSmashMap hx₀ hy₀ (TrivialRep G 1) f)).comp k)
        (suspendMap (TrivialRep G 1) h) := by
  have he : ∀ (t : I) z, (smashShift hx₀ hy₀ f V (σ t)).1
      ((repSmashMap hy₀ (smul_base hx₀ f) V (incl hx₀ f)).1 (h.1 z)) =
        ((suspendMap (TrivialRep G 1) h).comp (twistMap ha₀ (TrivialRep G 1) V)).1
          (Smash.mk (lineCoord G t) z) := fun t z ↦ by
    rw [smashShift_incl, symm_symm]
    exact (suspendMap_twistMap h (lineCoord G t) z).symm
  obtain ⟨k, hk⟩ := exists_factor_of_homotopic (P := repSmashMap hy₀ (smul_base hx₀ f) V
      (incl hx₀ f)) (h := h) (Q := smashCollapse hx₀ f V)
    (S := repSmashMap (suspBase (TrivialRep G 1) hx₀) (suspBase (TrivialRep G 1) hy₀) V
      (repSmashMap hx₀ hy₀ (TrivialRep G 1) f)) (R := smashShift hx₀ hy₀ f V)
    (e := (suspendMap (TrivialRep G 1) h).comp (twistMap ha₀ (TrivialRep G 1) V))
    (suspBase V ha₀) Smash.smul_base Smash.smul_base
    Smash.smul_base hf (smashCollapse_incl hx₀ hy₀ f) (continuous_smashShift hx₀ hy₀ f)
    (smashShift_zero hx₀ hy₀ f) (smashShift_one hx₀ hy₀ f) he
  exact ⟨k.comp (twistMap ha₀ V (TrivialRep G 1)),
    homotopic_of_comp_inverse hk (twistMap_comp_twistMap ha₀)⟩

/-- **Exactness in the second variable**: `ω₀ᴳ(A; X) → ω₀ᴳ(A; Y) → ω₀ᴳ(A; C(f))` is exact. -/
theorem StableClasses.exact_right : Function.Exact
    (mapHom (.id G a₀) f : StableClasses ha₀ hx₀ →+ StableClasses ha₀ hy₀)
    (mapHom (.id G a₀) (incl hx₀ f) : _ →+ StableClasses ha₀ (smul_base hx₀ f)) := by
  intro z
  constructor
  · intro hz
    obtain ⟨M, c, rfl⟩ := exists_stableClass_eq z
    rw [mapHom_apply, map_stableClass, ← stableClass_zeroClass (V := M.Space)] at hz
    obtain ⟨U, hU⟩ := exists_stab_eq hz
    have hr : ∀ (g : G) p, LinearEquiv.refl ℂ (U.Space × M.Space) (g • p) =
      g • LinearEquiv.refl ℂ (U.Space × M.Space) p := fun _ _ ↦ rfl
    rw [← stableClass_stab hr c]
    have hU' : repClassesMap (U.Space × M.Space) (.id G a₀) (incl hx₀ f)
        (stab (LinearEquiv.refl ℂ (U.Space × M.Space)) hr c) =
          zeroClass Smash.base Smash.smul_base :=
      ((stabClasses_repClassesMap _ hr _ _ c).symm.trans hU).trans (stabClasses_zeroClass _ hr)
    generalize stab (LinearEquiv.refl ℂ (U.Space × M.Space)) hr c = d at hU' ⊢
    induction d using Quotient.inductionOn with
    | h h =>
      have hh : PointedEquivariantHomotopic
          ((repSmashMap hy₀ (smul_base hx₀ f) _ (incl hx₀ f)).comp h)
          (.const Smash.base Smash.smul_base) := by
        have := Quotient.exact hU'
        rwa [repSmashMap_id] at this
      obtain ⟨k, hk⟩ := exists_suspendMap_homotopic f h hh
      obtain ⟨w, hw⟩ := (bijective_suspend (TrivialRep G 1) (hx₀ := ha₀) (hy₀ := hx₀)).2
        (stableClass (.mk k))
      refine ⟨w, injective_suspend (TrivialRep G 1) ?_⟩
      rw [mapHom_apply, suspend_map, hw]
      refine ((map_stableClass_of _ _ _).trans (congrArg stableClass ?_)).trans
        (suspend_stableClass (TrivialRep G 1) (PointedEquivariantHomotopyClasses.mk h)).symm
      refine Eq.trans ?_ (Quotient.sound hk)
      rw [repSmashMap_id, repClassesMap_mk, repSmashMap_id]
      rfl
  · rintro ⟨w, rfl⟩
    rw [mapHom_apply, mapHom_apply, map_map, map_congr (.refl _) (incl_comp_homotopic hx₀ f),
      map_const_right]

end Right

/-! ### Exactness in the first variable -/

section Left

variable {A X Y : Type*} [TopologicalSpace A] [MulAction G A] {a₀ : A}
  {ha₀ : ∀ g : G, g • a₀ = a₀} [TopologicalSpace X] [MulAction G X] {x₀ : X}
  {hx₀ : ∀ g : G, g • x₀ = x₀} [TopologicalSpace Y] [MulAction G Y] {y₀ : Y}
  {hy₀ : ∀ g : G, g • y₀ = y₀} (f : PointedEquivariantMap G X Y x₀ y₀)

open MappingCone

/-- **Exactness in the first variable**: `ω₀ᴳ(C(f); A) → ω₀ᴳ(Y; A) → ω₀ᴳ(X; A)` is exact. -/
theorem StableClasses.exact_left : Function.Exact
    (mapHom (incl hx₀ f) (.id G a₀) : StableClasses (smul_base hx₀ f) ha₀ →+
      StableClasses hy₀ ha₀)
    (mapHom f (.id G a₀) : _ →+ StableClasses hx₀ ha₀) := by
  intro z
  constructor
  · intro hz
    obtain ⟨M, c, rfl⟩ := exists_stableClass_eq z
    rw [mapHom_apply, map_stableClass, ← stableClass_zeroClass (V := M.Space)] at hz
    obtain ⟨U, hU⟩ := exists_stab_eq hz
    have hr : ∀ (g : G) p, LinearEquiv.refl ℂ (U.Space × M.Space) (g • p) =
      g • LinearEquiv.refl ℂ (U.Space × M.Space) p := fun _ _ ↦ rfl
    rw [← stableClass_stab hr c]
    have hU' : repClassesMap (U.Space × M.Space) f (.id G a₀)
        (stab (LinearEquiv.refl ℂ (U.Space × M.Space)) hr c) =
          zeroClass Smash.base Smash.smul_base :=
      ((stabClasses_repClassesMap _ hr _ _ c).symm.trans hU).trans (stabClasses_zeroClass _ hr)
    generalize stab (LinearEquiv.refl ℂ (U.Space × M.Space)) hr c = d at hU' ⊢
    induction d using Quotient.inductionOn with
    | h h =>
      have hh : PointedEquivariantHomotopic (h.comp (repSmashMap hx₀ hy₀ _ f))
          (.const Smash.base Smash.smul_base) := by
        have := Quotient.exact hU'
        rwa [repSmashMap_id] at this
      obtain ⟨H, hH⟩ := exists_extension hx₀ f Smash.smul_base h hh
      refine ⟨stableClass (.mk H), (map_stableClass_of _ _ _).trans (congrArg stableClass ?_)⟩
      rw [repClassesMap_mk, hH, repSmashMap_id]
      rfl
  · rintro ⟨w, rfl⟩
    rw [mapHom_apply, mapHom_apply, map_map, map_congr (incl_comp_homotopic hx₀ f) (.refl _),
      map_const_left]

end Left

/-! ### The graded sequences -/

section Graded

variable {A X Y : Type*} [TopologicalSpace A] [MulAction G A] {a₀ : A}
  {ha₀ : ∀ g : G, g • a₀ = a₀} [TopologicalSpace X] [MulAction G X] {x₀ : X}
  {hx₀ : ∀ g : G, g • x₀ = x₀} [TopologicalSpace Y] [MulAction G Y] {y₀ : Y}
  {hy₀ : ∀ g : G, g • y₀ = y₀} (f : PointedEquivariantMap G X Y x₀ y₀)

open MappingCone StableClasses

/-- Exactness of `ω₀ᴳ(A; S^W ∧ X) → ω₀ᴳ(A; S^W ∧ Y) → ω₀ᴳ(A; S^W ∧ C(f))`. -/
theorem StableClasses.exact_right_smash (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [DistribMulAction G W] : Function.Exact
      (mapHom (.id G a₀) (repSmashMap hx₀ hy₀ W f) :
        StableClasses ha₀ (suspBase W hx₀) →+ StableClasses ha₀ (suspBase W hy₀))
      (mapHom (.id G a₀) (repSmashMap hy₀ (smul_base hx₀ f) W (incl hx₀ f)) : _ →+
        StableClasses ha₀ (suspBase W (smul_base hx₀ f))) := by
  intro z
  constructor
  · intro hz
    refine (exact_right (repSmashMap hx₀ hy₀ W f) z).1 ?_
    rw [← smashCone_comp_smashMap_incl (hs₀ := onePoint_smul_infty) (hy₀ := hy₀) hx₀ f]
    have h := map_map (hx₀' := ha₀) (hx₀'' := ha₀) (hy₀' := suspBase W (smul_base hx₀ f))
      (hy₀'' := smul_base _ _) (.id G a₀) (repSmashMap hy₀ (smul_base hx₀ f) W (incl hx₀ f))
      (.id G a₀) (smashCone hx₀ f onePoint_smul_infty hy₀) z
    exact h.symm.trans ((congrArg _ hz).trans (mapHom _ _).map_zero)
  · rintro ⟨w, rfl⟩
    rw [mapHom_apply, mapHom_apply, map_map, ← repSmashMap_comp,
      map_congr (.refl _) (repSmashMap_homotopic (hy₀ := smul_base hx₀ f)
        (incl_comp_homotopic hx₀ f)), repSmashMap_const, map_const_right]

/-- Exactness of `ω₀ᴳ(S^W ∧ C(f); A) → ω₀ᴳ(S^W ∧ Y; A) → ω₀ᴳ(S^W ∧ X; A)`. -/
theorem StableClasses.exact_left_smash (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [DistribMulAction G W] : Function.Exact
      (mapHom (repSmashMap hy₀ (smul_base hx₀ f) W (incl hx₀ f)) (.id G a₀) :
        StableClasses (suspBase W (smul_base hx₀ f)) ha₀ →+ StableClasses (suspBase W hy₀) ha₀)
      (mapHom (repSmashMap hx₀ hy₀ W f) (.id G a₀) : _ →+
        StableClasses (suspBase W hx₀) ha₀) := by
  intro z
  constructor
  · intro hz
    obtain ⟨w, hw⟩ := (exact_left (repSmashMap hx₀ hy₀ W f) z).1 hz
    refine ⟨StableClasses.map (smashCone hx₀ f onePoint_smul_infty hy₀) (.id G a₀) w, ?_⟩
    rw [mapHom_apply, map_map, smashCone_comp_smashMap_incl (hs₀ := onePoint_smul_infty)
        (hy₀ := hy₀) hx₀ f]
    exact hw
  · rintro ⟨w, rfl⟩
    rw [mapHom_apply, mapHom_apply, map_map, ← repSmashMap_comp,
      map_congr (repSmashMap_homotopic (hy₀ := smul_base hx₀ f)
        (incl_comp_homotopic hx₀ f)) (.refl _), repSmashMap_const, map_const_left]

/-- **Proposition (6.3), first sequence** of T. tom Dieck, *Transformation Groups*, p. 142, for the
spectrum of spheres: `ω_nᴳ(A; X) → ω_nᴳ(A; Y) → ω_nᴳ(A; C(f))` is exact for each `n`. -/
theorem graded_exact_right (n : ℤ) : Function.Exact
    (gradedMapHom (.id G a₀) f n : GradedStableClasses ha₀ hx₀ n →+ GradedStableClasses ha₀ hy₀ n)
    (gradedMapHom (.id G a₀) (incl hx₀ f) n : _ →+
      GradedStableClasses ha₀ (smul_base hx₀ f) n) :=
  match n with
  | .ofNat 0 => exact_right f
  | .ofNat (n + 1) => by
    have h := exact_right (ha₀ := trivialBase (n + 1) ha₀) (hx₀ := hx₀) (hy₀ := hy₀) f
    rw [← repSmashMap_id (hx₀ := ha₀)] at h
    exact h
  | .negSucc n => exact_right_smash f (TrivialRep G (n + 1))

/-- **Proposition (6.3), second sequence** of T. tom Dieck, *Transformation Groups*, p. 142, for the
spectrum of spheres: `ω_nᴳ(C(f); A) → ω_nᴳ(Y; A) → ω_nᴳ(X; A)` is exact for each `n`. -/
theorem graded_exact_left (n : ℤ) : Function.Exact
    (gradedMapHom (incl hx₀ f) (.id G a₀) n : GradedStableClasses (smul_base hx₀ f) ha₀ n →+
      GradedStableClasses hy₀ ha₀ n)
    (gradedMapHom f (.id G a₀) n : _ →+ GradedStableClasses hx₀ ha₀ n) :=
  match n with
  | .ofNat 0 => exact_left f
  | .ofNat (n + 1) => exact_left_smash f (TrivialRep G (n + 1))
  | .negSucc n => by
    have h := exact_left (ha₀ := trivialBase (n + 1) ha₀) (hx₀ := hx₀) (hy₀ := hy₀) f
    rw [← repSmashMap_id (hx₀ := ha₀)] at h
    exact h

end Graded

end TopComb
