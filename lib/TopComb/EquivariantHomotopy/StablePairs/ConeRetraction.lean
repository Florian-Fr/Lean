module

public import TopComb.EquivariantHomotopy.PairTheories.PairQuotients
public import TopComb.EquivariantHomotopy.Suspension.Iterated
public import TopComb.EquivariantHomotopy.StableLocalization.ZeroSection

/-!
# Pushing maps into the mapping cone of a pair along a function

Let `(X, A)` be a pair of `G`-spaces, `C(A⁺ → X⁺)` the mapping cone (`TopComb.GTopPair.coneSpace`)
and `L` a pointed `G`-space whose base point is a `G`-cofibration. Let `S` be a `G`-subspace of `X`
such that the interiors of `S` and `A` cover `X`. A map `z : T → L ∧ C(A⁺ → X⁺)` and a function
`r : T → [0, 1]` which is `1` near the points with coordinate outside of the interior of `A` and `0`
near the points with coordinate outside of the interior of `S` define a map
`T → L ∧ C((S ∩ A)⁺ → S⁺)`: the coordinate `t` of a point `[a, t]` of the cone is replaced by
`min(t, r)`. For continuity the points near the base point are first moved to the base point.

* `TopComb.StablePairs.push`: the map on `L ∧ C(A⁺ → X⁺)`, for a parameter `r`;
* `TopComb.StablePairs.farSet N`: the closed set of the points far from the base point with
  coordinate in `N`;
* `TopComb.StablePairs.continuous_push`: continuity along a map `z` and a function `r`.

This is used for the excision property of the stable groups `ω_nᴳ(X, A)`; compare T. tom Dieck,
*Transformation Groups*, de Gruyter, 1987, pp. 146 and 150.
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval

universe u v

namespace TopComb

/-! ### Functions on a quotient -/

/-- The function on `X/E` defined by a function on `X` which is constant on `E`. -/
def Collapse.rawLift {G X C : Type*} [Group G] [MulAction G X] {E : SubMulAction G X} (F : X → C)
    (c : C) (h : ∀ x ∈ E, F x = c) : Collapse E → C :=
  Quot.lift (Sum.elim F fun _ ↦ c) (by rintro _ _ ⟨⟨x, hx⟩⟩; exact h x hx)

namespace StablePairs

/-! ### The coordinate of the cone -/

/-- The function `t ↦ max(0, (1 + s) t - s)` on `[0, 1]`. -/
def late (s t : I) : I := projIcc 0 1 zero_le_one ((1 + (s : ℝ)) * t - s)

theorem continuous_late : Continuous fun p : I × I ↦ late p.1 p.2 :=
  continuous_projIcc.comp (by fun_prop)

theorem late_zero_left (t : I) : late 0 t = t := by
  rw [late, Icc.coe_zero, add_zero, one_mul, sub_zero, projIcc_val]

theorem late_zero (s : I) : late s 0 = 0 :=
  projIcc_of_le_left _ (by simpa using s.2.1)

theorem late_one (s : I) : late s 1 = 1 :=
  projIcc_of_right_le _ (by simp)

theorem late_of_le {t : I} (h : (t : ℝ) ≤ 1 / 2) : late 1 t = 0 :=
  projIcc_of_le_left _ (by rw [Icc.coe_one]; linarith)

/-! ### Points and functions on the mapping cone of a pair -/

variable {G : Type u} [Group G] [TopologicalSpace G]

open PointedGSpace GTopPair

section Cone

variable (P : GTopPair G)

/-- The point `[a, t]` of the mapping cone of `A⁺ → X⁺`. -/
def conePt (a : P.sub) (t : I) : P.coneSpace := conePoint P.plusIncl (Sum.inl a) t

/-- The point of the mapping cone of `A⁺ → X⁺` given by a point of `X`. -/
def spacePt (x : P.carrier) : P.coneSpace := (map (coneIncl P.plusIncl)).1 (Sum.inl x)

theorem conePt_zero (a : P.sub) : conePt P a 0 = P.coneSpace.pt := conePoint_zero _ _

theorem conePt_one (a : P.sub) : conePt P a 1 = spacePt P a.1 := conePoint_one _ _

theorem smul_conePt (g : G) (a : P.sub) (t : I) : g • conePt P a t = conePt P (g • a) t := rfl

theorem smul_spacePt (g : G) (x : P.carrier) : g • spacePt P x = spacePt P (g • x) := rfl

theorem continuous_conePt : Continuous fun p : P.sub × I ↦ conePt P p.1 p.2 :=
  (continuous_conePoint P.plusIncl).comp ((continuous_inl.comp continuous_fst).prodMk
    continuous_snd)

theorem continuous_spacePt : Continuous (spacePt P) :=
  (map (coneIncl P.plusIncl)).1.continuous.comp continuous_inl

variable {P}

theorem cone_induction {p : P.coneSpace → Prop} (h₁ : ∀ a t, p (conePt P a t))
    (h₂ : ∀ x, p (spacePt P x)) (h₃ : p P.coneSpace.pt) (z : P.coneSpace) : p z := by
  induction z using MappingCone.induction with
  | hcone a t =>
    rcases a with a | a
    · exact h₁ a t
    · have h : p (conePoint P.plusIncl (addBasepoint P.sub).pt t) := by
        rw [conePoint_pt]
        exact h₃
      exact h
  | hincl y =>
    rcases y with x | x
    exacts [h₂ x, h₃]

/-- The function on the mapping cone of `A⁺ → X⁺` given by functions on `A × [0, 1]` and `X`. -/
def coneLift {C : Type*} (F : P.sub → I → C) (K : P.carrier → C) (c : C) (h₀ : ∀ a, F a 0 = c)
    (h₁ : ∀ a, F a 1 = K a.1) : P.coneSpace → C :=
  MappingCone.lift (addBasepoint P.sub : PointedGSpace.{u} G).smul_pt (map P.plusIncl)
    (fun a t ↦ a.elim (fun a ↦ F a t) fun _ ↦ c) (fun y ↦ y.elim K fun _ ↦ c)
    (by rintro (a | a); exacts [h₀ a, rfl]) (fun _ ↦ rfl) (by rintro (a | a); exacts [h₁ a, rfl])

variable {C : Type*} {F : P.sub → I → C} {K : P.carrier → C} {c : C} {h₀ : ∀ a, F a 0 = c}
  {h₁ : ∀ a, F a 1 = K a.1}

@[simp] theorem coneLift_conePt (a : P.sub) (t : I) : coneLift F K c h₀ h₁ (conePt P a t) = F a t :=
  rfl

@[simp] theorem coneLift_spacePt (x : P.carrier) : coneLift F K c h₀ h₁ (spacePt P x) = K x := rfl

@[simp] theorem coneLift_pt : coneLift F K c h₀ h₁ P.coneSpace.pt = c := rfl

theorem isClosed_cone_iff {D : Set P.coneSpace} :
    IsClosed D ↔ IsClosed {p : P.sub × I | conePt P p.1 p.2 ∈ D} ∧
      IsClosed {x | spacePt P x ∈ D} := by
  refine ⟨fun h ↦ ⟨h.preimage (continuous_conePt P), h.preimage (continuous_spacePt P)⟩,
    fun ⟨h₁, h₂⟩ ↦ AdjunctionSpace.isClosed_iff.2 ⟨?_, isClosed_sum_iff.2 ⟨h₂,
      isClosed_discrete _⟩⟩⟩
  have h3 : IsQuotientMap (Homeomorph.sumProdDistrib.symm :
      (P.sub × I) ⊕ (Unit × I) ≃ₜ (P.sub ⊕ Unit) × I) := Homeomorph.isQuotientMap _
  refine h3.isClosed_preimage.1 (isClosed_sum_iff.2 ⟨h₁, ?_⟩)
  by_cases hD : P.coneSpace.pt ∈ D
  · convert isClosed_univ using 1
    refine Set.eq_univ_of_forall fun q ↦ ?_
    have h' : conePoint P.plusIncl (addBasepoint P.sub).pt q.2 ∈ D := by rwa [conePoint_pt]
    exact h'
  · convert isClosed_empty using 1
    refine Set.eq_empty_of_forall_notMem fun q hq ↦ hD ?_
    have h' : conePoint P.plusIncl (addBasepoint P.sub).pt q.2 ∈ D := hq
    rwa [conePoint_pt] at h'

variable (P) in
/-- The map from `A × [0, 1] + X + *` onto the mapping cone of `A⁺ → X⁺`. -/
def conePts : (P.sub × I) ⊕ (P.carrier ⊕ Unit) → P.coneSpace :=
  Sum.elim (fun q ↦ conePt P q.1 q.2) (Sum.elim (spacePt P) fun _ ↦ P.coneSpace.pt)

theorem isQuotientMap_conePts : IsQuotientMap (conePts P) := by
  refine isQuotientMap_iff_isClosed.2 ⟨fun z ↦ ?_, fun D ↦ isClosed_cone_iff.trans
    ⟨fun h ↦ isClosed_sum_iff.2 ⟨h.1, isClosed_sum_iff.2 ⟨h.2, isClosed_discrete _⟩⟩,
      fun h ↦ ⟨(isClosed_sum_iff.1 h).1, (isClosed_sum_iff.1 (isClosed_sum_iff.1 h).2).1⟩⟩⟩
  induction z using cone_induction with
  | h₁ a t => exact ⟨.inl (a, t), rfl⟩
  | h₂ x => exact ⟨.inr (.inl x), rfl⟩
  | h₃ => exact ⟨.inr (.inr ()), rfl⟩

end Cone

/-! ### Truncation of the mapping cone of a pair -/

section Trunc

variable {P R : GTopPair G} (S : SubMulAction G P.carrier) (e : EquivariantMap G S R.carrier)
  (he : ∀ s : S, s.1 ∈ P.sub → e s ∈ R.sub)

open Classical in
/-- Let `e : S → R` be a `G`-map on a subspace `S` of `X` with `e(S ∩ A) ⊆ B`, for pairs `(X, A)`
and `(R, B)`. The function `C(A⁺ → X⁺) → C(B⁺ → R⁺)` is `[a, t] ↦ [e(a), min(t', r)]`,
`t' = max(0, 2 t - 1)`, for `a ∈ S ∩ A`; the points `x ∈ S ∖ A` are mapped to `e(x)` for `r = 1`,
and all other points to the base point. -/
def trunc (r : I) : P.coneSpace → R.coneSpace :=
  coneLift (fun a t ↦ if h : a.1 ∈ S then conePt R ⟨e ⟨a.1, h⟩, he _ a.2⟩ (min (late 1 t) r) else
      R.coneSpace.pt)
    (fun x ↦ if h : x ∈ S then (if hx : x ∈ P.sub then conePt R ⟨e ⟨x, h⟩, he _ hx⟩ r else
        if r = 1 then spacePt R (e ⟨x, h⟩) else R.coneSpace.pt) else R.coneSpace.pt)
    R.coneSpace.pt
    (fun a ↦ by
      split_ifs with h
      · rw [late_zero, min_eq_left nonneg', conePt_zero]
      · rfl)
    (fun a ↦ by
      split_ifs with h h'
      · rw [late_one, min_eq_right le_one']
      · exact (h' a.2).elim
      · exact (h' a.2).elim
      · rfl)

variable {S e he}

theorem trunc_pt (r : I) : trunc S e he r P.coneSpace.pt = R.coneSpace.pt := rfl

theorem trunc_cone_of_mem (r : I) {a : P.sub} (h : a.1 ∈ S) (t : I) :
    trunc S e he r (conePt P a t) = conePt R ⟨e ⟨a.1, h⟩, he _ a.2⟩ (min (late 1 t) r) :=
  dite_eq_left h

theorem trunc_cone_of_notMem (r : I) {a : P.sub} (h : a.1 ∉ S) (t : I) :
    trunc S e he r (conePt P a t) = R.coneSpace.pt := dite_eq_right h

theorem trunc_of_mem_of_mem (r : I) {x : P.carrier} (h : x ∈ S) (hx : x ∈ P.sub) :
    trunc S e he r (spacePt P x) = conePt R ⟨e ⟨x, h⟩, he _ hx⟩ r :=
  (dite_eq_left h).trans (dite_eq_left hx)

theorem trunc_one_of_mem {x : P.carrier} (h : x ∈ S) :
    trunc S e he 1 (spacePt P x) = spacePt R (e ⟨x, h⟩) := by
  by_cases hx : x ∈ P.sub
  · exact (trunc_of_mem_of_mem 1 h hx).trans (conePt_one _ _)
  · exact (dite_eq_left h).trans ((dite_eq_right hx).trans (ite_eq_left rfl))

theorem trunc_of_ne {r : I} (hr : r ≠ 1) {x : P.carrier} (h : x ∈ S) (hx : x ∉ P.sub) :
    trunc S e he r (spacePt P x) = R.coneSpace.pt :=
  (dite_eq_left h).trans ((dite_eq_right hx).trans (ite_eq_right hr))

theorem trunc_of_notMem (r : I) {x : P.carrier} (h : x ∉ S) :
    trunc S e he r (spacePt P x) = R.coneSpace.pt := dite_eq_right h

theorem trunc_zero (z : P.coneSpace) : trunc S e he 0 z = R.coneSpace.pt := by
  induction z using cone_induction with
  | h₁ a t =>
    by_cases h : a.1 ∈ S
    · rw [trunc_cone_of_mem 0 h t, min_eq_right nonneg', conePt_zero]
    · exact trunc_cone_of_notMem 0 h t
  | h₂ x =>
    by_cases h : x ∈ S
    · by_cases hx : x ∈ P.sub
      · rw [trunc_of_mem_of_mem 0 h hx, conePt_zero]
      · exact trunc_of_ne (zero_ne_one' I) h hx
    · exact trunc_of_notMem 0 h
  | h₃ => rfl

theorem trunc_smul (r : I) (g : G) (z : P.coneSpace) :
    trunc S e he r (g • z) = g • trunc S e he r z := by
  have hS : ∀ {x : P.carrier}, x ∉ S → g • x ∉ S := fun h h' ↦ h ((S.smul_mem_iff' g).1 h')
  induction z using cone_induction with
  | h₁ a t =>
    rw [smul_conePt]
    by_cases h : a.1 ∈ S
    · rw [trunc_cone_of_mem r h t, smul_conePt,
        trunc_cone_of_mem (a := g • a) r (S.smul_mem g h) t]
      exact congrArg (fun b ↦ conePt R b _) (Subtype.ext (e.map_smul g ⟨a.1, h⟩))
    · rw [trunc_cone_of_notMem r h t, trunc_cone_of_notMem (a := g • a) r (hS h) t,
        R.coneSpace.smul_pt]
  | h₂ x =>
    rw [smul_spacePt]
    by_cases h : x ∈ S
    · by_cases hx : x ∈ P.sub
      · rw [trunc_of_mem_of_mem r h hx, smul_conePt,
          trunc_of_mem_of_mem r (S.smul_mem g h) (P.sub.smul_mem g hx)]
        exact congrArg (fun b ↦ conePt R b _) (Subtype.ext (e.map_smul g ⟨x, h⟩))
      · by_cases hr : r = 1
        · subst hr
          rw [trunc_one_of_mem h, trunc_one_of_mem (S.smul_mem g h), smul_spacePt]
          exact congrArg (spacePt R) (e.map_smul g ⟨x, h⟩)
        · rw [trunc_of_ne hr h hx, R.coneSpace.smul_pt, trunc_of_ne hr (S.smul_mem g h) fun h' ↦
              hx ((P.sub.smul_mem_iff' g).1 h')]
    · rw [trunc_of_notMem r h, trunc_of_notMem r (hS h), R.coneSpace.smul_pt]
  | h₃ => rw [P.coneSpace.smul_pt, trunc_pt, R.coneSpace.smul_pt]

end Trunc

/-! ### The smash product with a well-pointed space -/

/-- A `G`-homotopy of a pointed `G`-space `L` which is constant on the base point, begins at the
identity and at the end maps the complement of the closed set `L₁ = far` to the base point. -/
structure Whisker {L : Type v} [TopologicalSpace L] [MulAction G L] (l₀ : L) where
  /-- The homotopy. -/
  H : C(I × L, L)
  /-- The closed set `L₁`. -/
  far : Set L
  isClosed_far : IsClosed far
  notMem_far : l₀ ∉ far
  smul_far : ∀ (g : G) l, g • l ∈ far ↔ l ∈ far
  H_smul : ∀ (g : G) t l, H (t, g • l) = g • H (t, l)
  H_zero : ∀ l, H (0, l) = l
  H_base : ∀ t, H (t, l₀) = l₀
  H_one : ∀ l ∉ far, H (1, l) = l₀

/-- The homotopy for a `G`-space whose base point is a `G`-cofibration. -/
theorem Whisker.nonempty {L : Type v} [TopologicalSpace L] [MulAction G L] [ContinuousSMul G L]
    {l₀ : L} (hl₀ : ∀ g : G, g • l₀ = l₀) (h : IsGCofibration G ({l₀} : Set L)) :
    Nonempty (Whisker (G := G) l₀) := by
  let A : SubMulAction G L := ⟨{l₀}, fun g x hx ↦ by
    obtain rfl : x = l₀ := hx
    exact hl₀ g⟩
  obtain ⟨H, w, hHG, hwG, hH0, hHA, hwA, hw⟩ := IsGCofibration.exists_relativeDeformation A h
  refine ⟨⟨H, {l | w l = 1}, isClosed_singleton.preimage w.continuous, fun h1 ↦ ?_, fun g l ↦ ?_,
    hHG, hH0, fun t ↦ hHA t l₀ rfl, fun l hl ↦ hw l hl⟩⟩
  · have h2 : w l₀ = 1 := h1
    rw [hwA l₀ rfl] at h2
    exact zero_ne_one h2
  · change w (g • l) = 1 ↔ w l = 1
    rw [hwG]

section Push

variable {L : Type v} [TopologicalSpace L] [MulAction G L] {l₀ : L} (hl₀ : ∀ g : G, g • l₀ = l₀)
  (W : Whisker (G := G) l₀) {P R : GTopPair G}

/-- The space `L ∧ C(A⁺ → X⁺)` of a pair `(X, A)`. -/
abbrev SmashCone (P : GTopPair G) : Type _ := Smash hl₀ P.coneSpace.smul_pt

section Def

variable (S : SubMulAction G P.carrier) (e : EquivariantMap G S R.carrier)
  (he : ∀ s : S, s.1 ∈ P.sub → e s ∈ R.sub)

/-- The function `L ∧ C(A⁺ → X⁺) → L ∧ C(B⁺ → R⁺)`, `l ∧ c ↦ H₁(l) ∧ trunc_r(c)`. -/
def push (r : I) : SmashCone hl₀ P → SmashCone hl₀ R :=
  Collapse.rawLift (fun p ↦ Smash.mk (W.H (1, p.1)) (trunc S e he r p.2)) Smash.base (by
    rintro ⟨l, c⟩ (h | h)
    · obtain rfl : l = l₀ := h
      exact (congrArg (Smash.mk · _) (W.H_base 1)).trans (Smash.mk_left _)
    · obtain rfl : c = P.coneSpace.pt := h
      exact Smash.mk_right _)

variable {S e he}

theorem push_mk (r : I) (l : L) (c : P.coneSpace) :
    push hl₀ W S e he r (Smash.mk l c) = Smash.mk (W.H (1, l)) (trunc S e he r c) := rfl

theorem push_base (r : I) : push hl₀ W S e he r Smash.base = Smash.base := rfl

theorem push_zero (z : SmashCone hl₀ P) : push hl₀ W S e he 0 z = Smash.base := by
  induction z using Smash.mk_induction with
  | h l c => rw [push_mk, trunc_zero, Smash.mk_right]

theorem push_smul (r : I) (g : G) (z : SmashCone hl₀ P) :
    push hl₀ W S e he r (g • z) = g • push hl₀ W S e he r z := by
  induction z using Smash.mk_induction with
  | h l c =>
    rw [Smash.smul_mk, push_mk, push_mk, Smash.smul_mk, trunc_smul, W.H_smul]

end Def

/-! ### The points far from the base point -/

/-- The points `[a, t]`, `t ≥ 1/2`, and `x` of `C(A⁺ → X⁺)` with coordinate `a`, `x` in `N`. -/
def coneOver (N : Set P.carrier) : P.coneSpace → Prop :=
  coneLift (fun a t ↦ (1 / 2 : ℝ) ≤ t ∧ a.1 ∈ N) (fun x ↦ x ∈ N) False
    (fun a ↦ propext (iff_false_intro fun h ↦ by
      have h1 : (1 / 2 : ℝ) ≤ ((0 : I) : ℝ) := h.1
      norm_num at h1))
    (fun a ↦ propext ⟨fun h ↦ h.2, fun h ↦ ⟨by norm_num, h⟩⟩)

theorem isClosed_coneOver {N : Set P.carrier} (hN : IsClosed N) : IsClosed {c | coneOver N c} :=
  isClosed_cone_iff.2 ⟨(isClosed_le continuous_const (continuous_subtype_val.comp
    continuous_snd)).inter (hN.preimage (continuous_subtype_val.comp continuous_fst)), hN⟩

/-- The points `l ∧ c` with `l ∈ L₁` and `c` as in `TopComb.StablePairs.coneOver`. -/
def farSet (N : Set P.carrier) : Set (SmashCone hl₀ P) :=
  {z | Collapse.rawLift (fun p : L × P.coneSpace ↦ p.1 ∈ W.far ∧ coneOver N p.2) False (by
    rintro ⟨l, c⟩ (h | h)
    · obtain rfl : l = l₀ := h
      exact propext (iff_false_intro fun h ↦ W.notMem_far h.1)
    · obtain rfl : c = P.coneSpace.pt := h
      exact propext (iff_false_intro fun h ↦ h.2)) z}

theorem mk_mem_farSet {N : Set P.carrier} {l : L} {c : P.coneSpace} :
    (Smash.mk l c : SmashCone hl₀ P) ∈ farSet hl₀ W N ↔ l ∈ W.far ∧ coneOver N c := Iff.rfl

theorem isClosed_farSet {N : Set P.carrier} (hN : IsClosed N) : IsClosed (farSet hl₀ W N) :=
  Collapse.isClosed_iff.2 ((W.isClosed_far.preimage continuous_fst).inter
    ((isClosed_coneOver hN).preimage continuous_snd))

theorem disjoint_farSet {N N' : Set P.carrier} (h : Disjoint N N') :
    Disjoint (farSet hl₀ W N) (farSet hl₀ W N') := by
  refine Set.disjoint_left.2 fun z hz hz' ↦ ?_
  induction z using Smash.mk_induction with
  | h l c =>
    have h1 := hz.2
    have h2 := hz'.2
    induction c using cone_induction with
    | h₁ a t => exact Set.disjoint_left.1 h h1.2 h2.2
    | h₂ x => exact Set.disjoint_left.1 h h1 h2
    | h₃ => exact h1

theorem smul_mem_farSet {N : Set P.carrier} (hN : ∀ (g : G) x, g • x ∈ N ↔ x ∈ N) (g : G)
    (z : SmashCone hl₀ P) : g • z ∈ farSet hl₀ W N ↔ z ∈ farSet hl₀ W N := by
  induction z using Smash.mk_induction with
  | h l c =>
    rw [Smash.smul_mk, mk_mem_farSet, mk_mem_farSet, W.smul_far]
    refine and_congr_right fun _ ↦ ?_
    induction c using cone_induction with
    | h₁ a t => exact and_congr_right fun _ ↦ hN g a.1
    | h₂ x => exact hN g x
    | h₃ => rw [P.coneSpace.smul_pt]

/-! ### Continuity -/

section Continuity

variable {hl₀} {W}

/-- The map from `L × (A × [0, 1] + X + *) × [0, 1]` onto `(L ∧ C(A⁺ → X⁺)) × [0, 1]`. -/
def cover (hl₀ : ∀ g : G, g • l₀ = l₀) (P : GTopPair G)
    (p : (L × ((P.sub × I) ⊕ (P.carrier ⊕ Unit))) × I) : SmashCone hl₀ P × I :=
  (Smash.mk p.1.1 (conePts P p.1.2), p.2)

theorem isQuotientMap_cover [LocallyCompactSpace L] : IsQuotientMap (cover hl₀ P) := by
  have h1 : IsQuotientMap (Prod.map (id : L → L) (conePts P)) :=
    (Homeomorph.prodComm _ _).isQuotientMap.comp
      ((isQuotientMap_conePts.prodMap_id_of_locallyCompact (C := L)).comp
        (Homeomorph.prodComm _ _).isQuotientMap)
  exact ((Smash.isCollapse_mk hl₀ P.coneSpace.smul_pt).isQuotientMap.comp
    h1).prodMap_id_of_locallyCompact

variable {S : SubMulAction G P.carrier} {e : EquivariantMap G S R.carrier}
  {he : ∀ s : S, s.1 ∈ P.sub → e s ∈ R.sub}

omit [MulAction G L] in
theorem continuous_mk_comp {G' : Type*} [Group G'] [MulAction G' L] {Y : Type*} [TopologicalSpace Y]
    [MulAction G' Y] {hl : ∀ g : G', g • l₀ = l₀} {y₀ : Y} {hy : ∀ g : G', g • y₀ = y₀} {T : Type*}
    [TopologicalSpace T] {a : T → L} {b : T → Y} (ha : Continuous a) (hb : Continuous b) :
    Continuous fun t ↦ (Smash.mk (a t) (b t) : Smash hl hy) :=
  Collapse.continuous_mk.comp (ha.prodMk hb)

/-- Near a point with `a ∈ int(S)` the map is continuous on the cones. -/
private theorem continuousAt_cone (l : L) (a : P.sub) (t r : I)
    (h : l ∉ W.far ∨ (t : ℝ) < 1 / 2 ∨ a.1 ∈ interior (S : Set P.carrier)) :
    ContinuousAt (fun p : (L × (P.sub × I)) × I ↦ push hl₀ W S e he p.2
      (Smash.mk p.1.1 (conePt P p.1.2.1 p.1.2.2))) ((l, (a, t)), r) := by
  rcases h with h | h | h
  · refine (continuousAt_const (y := Smash.base)).congr ?_
    have h1 : {p : (L × (P.sub × I)) × I | p.1.1 ∉ W.far} ∈ 𝓝 ((l, (a, t)), r) :=
      (W.isClosed_far.isOpen_compl.preimage (by fun_prop)).mem_nhds h
    filter_upwards [h1] with p hp
    rw [push_mk, W.H_one _ hp, Smash.mk_left]
  · refine (continuousAt_const (y := Smash.base)).congr ?_
    have h1 : {p : (L × (P.sub × I)) × I | (p.1.2.2 : ℝ) < 1 / 2} ∈ 𝓝 ((l, (a, t)), r) :=
      (isOpen_lt (by fun_prop) continuous_const).mem_nhds h
    filter_upwards [h1] with p hp
    rw [push_mk]
    by_cases h2 : p.1.2.1.1 ∈ S
    · rw [trunc_cone_of_mem _ h2, late_of_le (le_of_lt hp), min_eq_left nonneg', conePt_zero,
        Smash.mk_right]
    · rw [trunc_cone_of_notMem _ h2, Smash.mk_right]
  · let U : Set ((L × (P.sub × I)) × I) := {p | p.1.2.1.1 ∈ interior (S : Set P.carrier)}
    have hU : IsOpen U := isOpen_interior.preimage (by fun_prop)
    refine ContinuousOn.continuousAt (s := U) ?_ (hU.mem_nhds h)
    rw [continuousOn_iff_continuous_domRestrict]
    have hS : ∀ p : U, p.1.1.2.1.1 ∈ S := fun p ↦ interior_subset (s := (S : Set P.carrier)) p.2
    have h0 : Continuous fun p : U ↦ e ⟨p.1.1.2.1.1, hS p⟩ :=
      e.continuous.comp (Continuous.subtype_mk (by fun_prop) _)
    have h2 : Continuous fun p : U ↦ min (late 1 p.1.1.2.2) p.1.2 :=
      (continuous_late.comp (continuous_const.prodMk (by fun_prop))).min (by fun_prop)
    have h1 : Continuous fun p : U ↦ (Smash.mk (W.H (1, p.1.1.1)) (conePt R
        ⟨e ⟨p.1.1.2.1.1, hS p⟩, he _ p.1.1.2.1.2⟩ (min (late 1 p.1.1.2.2) p.1.2)) :
          SmashCone hl₀ R) :=
      continuous_mk_comp (W.H.continuous.comp (by fun_prop))
        ((continuous_conePt R).comp ((h0.subtype_mk _).prodMk h2))
    refine h1.congr fun p ↦ ?_
    change _ = push hl₀ W S e he p.1.2 (Smash.mk p.1.1.1 (conePt P _ p.1.1.2.2))
    rw [push_mk, trunc_cone_of_mem _ (hS p)]

/-- Near a point with `x ∈ int(S) ∩ int(A)` the map is continuous on `X`. -/
private theorem continuousAt_space (l : L) (x : P.carrier) (r : I)
    (h : l ∉ W.far ∨ x ∈ interior (S : Set P.carrier) ∩ interior (P.sub : Set P.carrier)) :
    ContinuousAt (fun p : (L × P.carrier) × I ↦ push hl₀ W S e he p.2
      (Smash.mk p.1.1 (spacePt P p.1.2))) ((l, x), r) := by
  rcases h with h | h
  · refine (continuousAt_const (y := Smash.base)).congr ?_
    have h1 : {p : (L × P.carrier) × I | p.1.1 ∉ W.far} ∈ 𝓝 ((l, x), r) :=
      (W.isClosed_far.isOpen_compl.preimage (by fun_prop)).mem_nhds h
    filter_upwards [h1] with p hp
    rw [push_mk, W.H_one _ hp, Smash.mk_left]
  · let U : Set ((L × P.carrier) × I) :=
      {p | p.1.2 ∈ interior (S : Set P.carrier) ∩ interior (P.sub : Set P.carrier)}
    have hU : IsOpen U := (isOpen_interior.inter isOpen_interior).preimage (by fun_prop)
    refine ContinuousOn.continuousAt (s := U) ?_ (hU.mem_nhds h)
    rw [continuousOn_iff_continuous_domRestrict]
    have hS : ∀ p : U, p.1.1.2 ∈ S := fun p ↦ interior_subset (s := (S : Set P.carrier)) p.2.1
    have hA : ∀ p : U, p.1.1.2 ∈ P.sub := fun p ↦
      interior_subset (s := (P.sub : Set P.carrier)) p.2.2
    have h0 : Continuous fun p : U ↦ e ⟨p.1.1.2, hS p⟩ :=
      e.continuous.comp (Continuous.subtype_mk (by fun_prop) _)
    have h1 : Continuous fun p : U ↦ (Smash.mk (W.H (1, p.1.1.1)) (conePt R
        ⟨e ⟨p.1.1.2, hS p⟩, he _ (hA p)⟩ p.1.2) : SmashCone hl₀ R) :=
      continuous_mk_comp (W.H.continuous.comp (by fun_prop))
        ((continuous_conePt R).comp ((h0.subtype_mk _).prodMk (by fun_prop)))
    refine h1.congr fun p ↦ ?_
    change _ = push hl₀ W S e he p.1.2 (Smash.mk p.1.1.1 (spacePt P _))
    rw [push_mk, trunc_of_mem_of_mem _ (hS p) (hA p)]

/-- **Continuity where both coordinates are interior**: `push` is continuous on the product of
`[0, 1]` with the complement of the points far from the base point with coordinate outside of
`int(S) ∩ int(A)`. -/
theorem continuousOn_push [LocallyCompactSpace L] :
    ContinuousOn (fun p : SmashCone hl₀ P × I ↦ push hl₀ W S e he p.2 p.1)
      {p | p.1 ∉ farSet hl₀ W (interior (S : Set P.carrier))ᶜ ∧
        p.1 ∉ farSet hl₀ W (interior (P.sub : Set P.carrier))ᶜ} := by
  have hN : ∀ B : Set P.carrier, IsOpen {z | z ∉ farSet hl₀ W (interior B)ᶜ} := fun B ↦
    (isClosed_farSet hl₀ W isOpen_interior.isClosed_compl).isOpen_compl
  have hO := ((hN S).inter (hN P.sub)).preimage
    (continuous_fst : Continuous fun p : SmashCone hl₀ P × I ↦ p.1)
  refine (isQuotientMap_cover.continuousOn_isOpen_iff hO).2 ?_
  rintro ⟨⟨l, (⟨a, t⟩ | (x | x))⟩, r⟩ ⟨h1, h2⟩ <;> refine ContinuousAt.continuousWithinAt ?_
  · have hι : IsOpenEmbedding fun p : (L × (P.sub × I)) × I ↦
        (((p.1.1, Sum.inl p.1.2), p.2) : (L × ((P.sub × I) ⊕ (P.carrier ⊕ Unit))) × I) :=
      (IsOpenEmbedding.id.prodMap IsOpenEmbedding.inl).prodMap IsOpenEmbedding.id
    refine (hι.continuousAt_iff (x := ((l, (a, t)), r))).1 (continuousAt_cone l a t r ?_)
    by_contra! h3
    exact h1 ⟨h3.1, h3.2.1, h3.2.2⟩
  · have hι : IsOpenEmbedding fun p : (L × P.carrier) × I ↦
        (((p.1.1, Sum.inr (Sum.inl p.1.2)), p.2) :
          (L × ((P.sub × I) ⊕ (P.carrier ⊕ Unit))) × I) :=
      (IsOpenEmbedding.id.prodMap (IsOpenEmbedding.inr.comp IsOpenEmbedding.inl)).prodMap
        IsOpenEmbedding.id
    refine (hι.continuousAt_iff (x := ((l, x), r))).1 (continuousAt_space l x r ?_)
    by_contra! h3
    exact h3.2 ⟨by_contra fun h4 ↦ h1 ⟨h3.1, h4⟩, by_contra fun h4 ↦ h2 ⟨h3.1, h4⟩⟩
  · have hι : IsOpenEmbedding fun p : (L × Unit) × I ↦
        (((p.1.1, Sum.inr (Sum.inr p.1.2)), p.2) :
          (L × ((P.sub × I) ⊕ (P.carrier ⊕ Unit))) × I) :=
      (IsOpenEmbedding.id.prodMap (IsOpenEmbedding.inr.comp IsOpenEmbedding.inr)).prodMap
        IsOpenEmbedding.id
    refine (hι.continuousAt_iff (x := ((l, x), r))).1 ?_
    exact (continuousAt_const (y := Smash.base)).congr
      (.of_forall fun p ↦ (Smash.mk_right _).symm)

end Continuity

end Push

end StablePairs

end TopComb
