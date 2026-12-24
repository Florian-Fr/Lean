module

public import TopComb.TransformationGroups.SigmaHomology.Integral
public import TopComb.Connectivity.Glue

/-!
# Double mapping cylinders of compact Hausdorff spaces: Mayer–Vietoris and connectivity

Let `α : T → S₁` and `β : T → S₂` be surjective maps of compact Hausdorff spaces. A **presentation**
of a Hausdorff space `X` as the double mapping cylinder of `α` and `β`
(`TopComb.CylinderPresentation α β X`) is a surjective map `π : T × [0,1] → X` whose only
identifications are those of `α` at the end 0 and those of `β` at the end 1. Then `X` is the union
of the open sets `{s < 2/3}` and `{s > 1/3}`, which contract onto `S₁` and `S₂` and whose
intersection contracts onto `T`.

* `TopComb.CylinderPresentation.end₀`, `TopComb.CylinderPresentation.end₁`: the inclusions
  `S₁ → X` and `S₂ → X`.
* `TopComb.CylinderPresentation.push_end₀_eq_push_end₁_iff`,
  `TopComb.CylinderPresentation.exists_connecting`: the Mayer–Vietoris sequence
  `H_{q+1}(S₁) ⊕ H_{q+1}(S₂) → H_{q+1}(X) → H_q(T) → H_q(S₁) ⊕ H_q(S₂) → H_q(X)`.
* `TopComb.CylinderPresentation.simplyConnectedSpace`: `X` is simply connected if `S₁` and `S₂` are
  and `T` is path connected.
-/

@[expose] public section

noncomputable section

open Set TopologicalSpace unitInterval

namespace TopComb

variable {T S₁ S₂ X : Type} [TopologicalSpace T] [TopologicalSpace S₁] [TopologicalSpace S₂]
  [TopologicalSpace X]

/-- The value of a map descended along a quotient map. -/
theorem _root_.Topology.IsQuotientMap.lift_map_apply {A B C : Type*} [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace C] {f : C(A, B)} (hf : Topology.IsQuotientMap f)
    (g : C(A, C)) (h : Function.FactorsThrough g f) (a : A) : hf.lift g h (f a) = g a :=
  DFunLike.congr_fun (hf.lift_comp g h) a

/-- **A presentation of `X` as the double mapping cylinder** of surjective maps `α : T → S₁` and
`β : T → S₂`: a surjective map `π : T × [0,1] → X` which identifies `(a, 0)` with `(b, 0)` for
`α a = α b`, identifies `(a, 1)` with `(b, 1)` for `β a = β b`, and nothing else. -/
structure CylinderPresentation (α : C(T, S₁)) (β : C(T, S₂)) (X : Type) [TopologicalSpace X] where
  /-- The projection `T × [0,1] → X`. -/
  proj : C(T × I, X)
  surjective : Function.Surjective proj
  surjective_left : Function.Surjective α
  surjective_right : Function.Surjective β
  zero_iff : ∀ a b, proj (a, 0) = proj (b, 0) ↔ α a = α b
  one_iff : ∀ a b, proj (a, 1) = proj (b, 1) ↔ β a = β b
  snd_eq : ∀ a b s t, proj (a, s) = proj (b, t) → s = t
  fst_eq : ∀ a b s, s ≠ 0 → s ≠ 1 → proj (a, s) = proj (b, s) → a = b

namespace CylinderPresentation

variable {α : C(T, S₁)} {β : C(T, S₂)} (P : CylinderPresentation α β X)

/-- The presentation with the two ends exchanged. -/
def symm : CylinderPresentation β α X where
  proj := P.proj.comp ((ContinuousMap.id T).prodMap ⟨σ, unitInterval.continuous_symm⟩)
  surjective x := by
    obtain ⟨⟨a, s⟩, rfl⟩ := P.surjective x
    exact ⟨(a, σ s), congrArg (fun t => P.proj (a, t)) (unitInterval.symm_symm s)⟩
  surjective_left := P.surjective_right
  surjective_right := P.surjective_left
  zero_iff a b := by
    change P.proj (a, σ 0) = P.proj (b, σ 0) ↔ _
    rw [unitInterval.symm_zero]
    exact P.one_iff a b
  one_iff a b := by
    change P.proj (a, σ 1) = P.proj (b, σ 1) ↔ _
    rw [unitInterval.symm_one]
    exact P.zero_iff a b
  snd_eq a b s t h := unitInterval.symm_bijective.injective (P.snd_eq a b _ _ h)
  fst_eq a b s h₀ h₁ h := P.fst_eq a b (σ s) (fun h => h₁ (unitInterval.symm_eq_zero.1 h))
    (fun h => h₀ (unitInterval.symm_eq_one.1 h)) h

theorem symm_proj (a : T) (s : I) : P.symm.proj (a, s) = P.proj (a, σ s) :=
  rfl

variable [CompactSpace T] [T2Space X]

theorem isQuotientMap : Topology.IsQuotientMap P.proj :=
  P.proj.continuous.isClosedMap.isQuotientMap P.proj.continuous P.surjective

/-- The height `X → [0,1]`, `π(a, s) ↦ s`. -/
def height : C(X, I) :=
  P.isQuotientMap.lift ContinuousMap.snd fun p q h => P.snd_eq p.1 q.1 p.2 q.2 h

@[simp] theorem height_proj (a : T) (s : I) : P.height (P.proj (a, s)) = s :=
  P.isQuotientMap.lift_map_apply ContinuousMap.snd
    (fun p q h => P.snd_eq p.1 q.1 p.2 q.2 h) (a, s)

@[simp] theorem height_symm (x : X) : P.symm.height x = σ (P.height x) := by
  obtain ⟨⟨a, s⟩, rfl⟩ := P.surjective x
  have := P.symm.height_proj a (σ s)
  rw [symm_proj, unitInterval.symm_symm] at this
  rw [this, height_proj]

/-- The projection over a subset of `X`. -/
def projRestrict (W : Set X) : C(P.proj ⁻¹' W, W) :=
  ⟨W.restrictPreimage P.proj, P.proj.continuous.restrictPreimage⟩

theorem isQuotientMap_restrict {W : Set X} (hW : IsOpen W) :
    Topology.IsQuotientMap (P.projRestrict W) :=
  P.isQuotientMap.restrictPreimage_isOpen hW

/-- The open part `{s < 2/3}` of the double mapping cylinder. -/
def lower : Set X := {x | (P.height x : ℝ) < 2 / 3}

/-- The open part `{s > 1/3}` of the double mapping cylinder. -/
def upper : Set X := {x | 1 / 3 < (P.height x : ℝ)}

theorem isOpen_lower : IsOpen P.lower :=
  isOpen_lt (continuous_subtype_val.comp P.height.continuous) continuous_const

theorem isOpen_upper : IsOpen P.upper :=
  isOpen_lt continuous_const (continuous_subtype_val.comp P.height.continuous)

theorem lower_union_upper : P.lower ∪ P.upper = univ :=
  eq_univ_of_forall fun x => by
    rcases lt_or_ge (P.height x : ℝ) (2 / 3) with h | h
    · exact .inl h
    · exact .inr (show 1 / 3 < (P.height x : ℝ) by linarith)

theorem symm_lower : P.symm.lower = P.upper := by
  ext x
  change ((P.symm.height x : I) : ℝ) < 2 / 3 ↔ 1 / 3 < (P.height x : ℝ)
  rw [height_symm, unitInterval.coe_symm_eq]
  constructor <;> intro h <;> linarith

/-- The parameter `s ↦ max (t s) (3 s - 2)` of the contraction of the lower part. -/
def squeeze (t s : I) : I :=
  ⟨max (t * s) (3 * s - 2), le_max_of_le_left (mul_nonneg t.2.1 s.2.1),
    max_le ((mul_le_of_le_one_left s.2.1 t.2.2).trans s.2.2) (by linarith [s.2.2])⟩

theorem continuous_squeeze : Continuous fun p : I × I => squeeze p.1 p.2 := by
  unfold squeeze
  fun_prop

theorem squeeze_zero (t : I) : squeeze t 0 = 0 :=
  Subtype.ext (by simp [squeeze])

theorem squeeze_one (t : I) : squeeze t 1 = 1 :=
  Subtype.ext (by
    change max ((t : ℝ) * 1) (3 * 1 - 2) = 1
    rw [mul_one, max_eq_right (by linarith [t.2.2])]
    norm_num)

theorem one_squeeze (s : I) : squeeze 1 s = s :=
  Subtype.ext (by
    change max (1 * (s : ℝ)) (3 * s - 2) = s
    rw [one_mul, max_eq_left (by linarith [s.2.2])])

theorem zero_squeeze {s : I} (h : (s : ℝ) < 2 / 3) : squeeze 0 s = 0 :=
  Subtype.ext (by
    change max (0 * (s : ℝ)) (3 * s - 2) = 0
    rw [zero_mul, max_eq_left (by linarith)])

theorem squeeze_lt {t s : I} (h : (s : ℝ) < 2 / 3) : (squeeze t s : ℝ) < 2 / 3 :=
  max_lt ((mul_le_of_le_one_left s.2.1 t.2.2).trans_lt h) (by linarith)

theorem isQuotientMap_prod : Topology.IsQuotientMap ((ContinuousMap.id I).prodMap P.proj) :=
  ((ContinuousMap.id I).prodMap P.proj).continuous.isClosedMap.isQuotientMap
    ((ContinuousMap.id I).prodMap P.proj).continuous
    (Function.surjective_id.prodMap P.surjective)

/-- The deformation `(t, π(a, s)) ↦ π(a, squeeze t s)` of `X`. -/
def deform : C(I × X, X) :=
  P.isQuotientMap_prod.lift ⟨fun p => P.proj (p.2.1, squeeze p.1 p.2.2), P.proj.continuous.comp
    ((continuous_fst.comp continuous_snd).prodMk (continuous_squeeze.comp
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))⟩ (by
    rintro ⟨t, a, s⟩ ⟨t', b, s'⟩ h
    obtain rfl : t = t' := congrArg Prod.fst h
    have h₂ : P.proj (a, s) = P.proj (b, s') := congrArg Prod.snd h
    obtain rfl := P.snd_eq _ _ _ _ h₂
    change P.proj (a, squeeze t s) = P.proj (b, squeeze t s)
    by_cases h₀ : s = 0
    · subst h₀
      rwa [squeeze_zero]
    by_cases h₁ : s = 1
    · subst h₁
      rwa [squeeze_one]
    rw [P.fst_eq a b s h₀ h₁ h₂])

theorem deform_proj (t s : I) (a : T) : P.deform (t, P.proj (a, s)) = P.proj (a, squeeze t s) :=
  P.isQuotientMap_prod.lift_map_apply _ _ (t, a, s)

variable [T2Space S₁]

include P in
omit [T2Space X] in
theorem isQuotientMap_left : Topology.IsQuotientMap α :=
  α.continuous.isClosedMap.isQuotientMap α.continuous P.surjective_left

/-- The inclusion `S₁ → X`, `α(a) ↦ π(a, 0)`. -/
def end₀ : C(S₁, X) :=
  P.isQuotientMap_left.lift (P.proj.comp ((ContinuousMap.id T).prodMk (.const T 0)))
    fun a b h => (P.zero_iff a b).2 h

omit [T2Space X] in
theorem end₀_apply (a : T) : P.end₀ (α a) = P.proj (a, 0) :=
  P.isQuotientMap_left.lift_map_apply _ _ a

theorem end₀_mem (x : S₁) : P.end₀ x ∈ P.lower := by
  obtain ⟨a, rfl⟩ := P.surjective_left x
  change ((P.height _ : I) : ℝ) < _
  rw [end₀_apply, height_proj]
  norm_num

/-- The inclusion of `S₁` into the lower part. -/
def toLower : C(S₁, P.lower) := ⟨fun x => ⟨P.end₀ x, P.end₀_mem x⟩, by fun_prop⟩

/-- The projection `{s < 2/3} → S₁`, `π(a, s) ↦ α(a)`. -/
def ofLower : C(P.lower, S₁) :=
  (P.isQuotientMap_restrict P.isOpen_lower).lift
    ⟨fun p => α p.1.1, by fun_prop⟩ (by
      rintro ⟨⟨a, s⟩, ha⟩ ⟨⟨b, s'⟩, hb⟩ h
      have h₂ : P.proj (a, s) = P.proj (b, s') := congrArg Subtype.val h
      obtain rfl := P.snd_eq _ _ _ _ h₂
      change α a = α b
      by_cases h₀ : s = 0
      · subst h₀
        exact (P.zero_iff a b).1 h₂
      · have h₁ : s ≠ 1 := by
          rintro rfl
          have : ((P.height (P.proj (a, 1)) : I) : ℝ) < 2 / 3 := ha
          rw [height_proj] at this
          norm_num at this
        rw [P.fst_eq a b s h₀ h₁ h₂])

omit [T2Space S₁] in
theorem ofLower_apply (a : T) (s : I) (h : P.proj (a, s) ∈ P.lower) :
    P.ofLower ⟨P.proj (a, s), h⟩ = α a :=
  (P.isQuotientMap_restrict P.isOpen_lower).lift_map_apply _ _ ⟨(a, s), h⟩

/-- **The lower part contracts onto `S₁`.** -/
def lowerEquiv : ContinuousMap.HomotopyEquiv S₁ P.lower where
  toFun := P.toLower
  invFun := P.ofLower
  left_inv := by
    have : P.ofLower.comp P.toLower = .id _ := by
      ext1 x
      obtain ⟨a, rfl⟩ := P.surjective_left x
      have h : P.toLower (α a) = ⟨P.proj (a, 0), P.end₀_apply a ▸ P.end₀_mem (α a)⟩ :=
        Subtype.ext (P.end₀_apply a)
      exact (congrArg P.ofLower h).trans (P.ofLower_apply a 0 _)
    rw [this]
  right_inv := by
    have hm : ∀ p : I × P.lower, P.deform (p.1, p.2) ∈ P.lower := by
      rintro ⟨t, x, hx⟩
      obtain ⟨⟨a, s⟩, rfl⟩ := P.surjective x
      change ((P.height _ : I) : ℝ) < _
      have hx' : ((P.height (P.proj (a, s)) : I) : ℝ) < 2 / 3 := hx
      rw [height_proj] at hx'
      rw [deform_proj, height_proj]
      exact squeeze_lt hx'
    refine ⟨⟨⟨fun p => ⟨P.deform (p.1, p.2), hm p⟩, by fun_prop⟩, ?_, ?_⟩⟩
    · rintro ⟨x, hx⟩
      obtain ⟨⟨a, s⟩, rfl⟩ := P.surjective x
      have hx' : ((P.height (P.proj (a, s)) : I) : ℝ) < 2 / 3 := hx
      rw [height_proj] at hx'
      refine Subtype.ext ?_
      change P.deform (0, P.proj (a, s)) = P.end₀ (P.ofLower ⟨P.proj (a, s), hx⟩)
      rw [deform_proj, zero_squeeze hx', ofLower_apply, end₀_apply]
    · rintro ⟨x, hx⟩
      obtain ⟨⟨a, s⟩, rfl⟩ := P.surjective x
      refine Subtype.ext ?_
      change P.deform (1, P.proj (a, s)) = P.proj (a, s)
      rw [deform_proj, one_squeeze]

/-- The projection `{1/3 < s < 2/3} → T`. -/
def ofMiddle : C((P.lower ∩ P.upper : Set X), T) :=
  (P.isQuotientMap_restrict (P.isOpen_lower.inter P.isOpen_upper)).lift
    ⟨fun p => p.1.1, by fun_prop⟩ (by
      rintro ⟨⟨a, s⟩, ha⟩ ⟨⟨b, s'⟩, hb⟩ h
      have h₂ : P.proj (a, s) = P.proj (b, s') := congrArg Subtype.val h
      obtain rfl := P.snd_eq _ _ _ _ h₂
      have h₃ : ((P.height (P.proj (a, s)) : I) : ℝ) < 2 / 3 := ha.1
      have h₄ : 1 / 3 < ((P.height (P.proj (a, s)) : I) : ℝ) := ha.2
      rw [height_proj] at h₃ h₄
      refine P.fst_eq a b s ?_ ?_ h₂
      · rintro rfl
        norm_num at h₄
      · rintro rfl
        norm_num at h₃)

omit [T2Space S₁] in
theorem ofMiddle_apply (a : T) (s : I) (h : P.proj (a, s) ∈ P.lower ∩ P.upper) :
    P.ofMiddle ⟨P.proj (a, s), h⟩ = a :=
  (P.isQuotientMap_restrict (P.isOpen_lower.inter P.isOpen_upper)).lift_map_apply _ _
    ⟨(a, s), h⟩

omit [T2Space S₁] in
theorem proj_mem_middle (a : T) {s : I} (h₁ : 1 / 3 < (s : ℝ)) (h₂ : (s : ℝ) < 2 / 3) :
    P.proj (a, s) ∈ P.lower ∩ P.upper :=
  ⟨(congrArg Subtype.val (P.height_proj a s)).trans_lt h₂,
    h₁.trans_eq (congrArg Subtype.val (P.height_proj a s)).symm⟩

/-- The parameter 1/2. -/
def half : I := ⟨1 / 2, by norm_num, by norm_num⟩

/-- The inclusion of `T` into the middle part, `a ↦ π(a, 1/2)`. -/
def toMiddle : C(T, (P.lower ∩ P.upper : Set X)) :=
  ⟨fun a => ⟨P.proj (a, half), P.proj_mem_middle a (by norm_num [half]) (by norm_num [half])⟩,
    by fun_prop⟩

/-- **The middle part contracts onto `T`.** -/
def middleEquiv : ContinuousMap.HomotopyEquiv T (P.lower ∩ P.upper : Set X) where
  toFun := P.toMiddle
  invFun := P.ofMiddle
  left_inv := by
    have : P.ofMiddle.comp P.toMiddle = .id _ :=
      ContinuousMap.ext fun a => P.ofMiddle_apply a half _
    rw [this]
  right_inv := by
    let c (t s : I) : I := ⟨(1 - t) * (1 / 2) + t * s, by
      have := t.2.1; have := t.2.2; have := s.2.1; positivity, by
      have := t.2.1; have := t.2.2; have := s.2.2; nlinarith⟩
    have hc : Continuous fun p : I × I => c p.1 p.2 := by
      dsimp only [c]
      fun_prop
    have hm (p : I × (P.lower ∩ P.upper : Set X)) :
        P.proj (P.ofMiddle p.2, c p.1 (P.height p.2)) ∈ P.lower ∩ P.upper := by
      obtain ⟨t, x, h₁, h₂⟩ := p
      have h₁' : ((P.height x : I) : ℝ) < 2 / 3 := h₁
      have h₂' : 1 / 3 < ((P.height x : I) : ℝ) := h₂
      have := t.2.1
      have := t.2.2
      refine P.proj_mem_middle _ ?_ ?_
      · change 1 / 3 < (1 - (t : ℝ)) * (1 / 2) + t * (P.height x : ℝ)
        nlinarith
      · change (1 - (t : ℝ)) * (1 / 2) + t * (P.height x : ℝ) < 2 / 3
        nlinarith
    refine ⟨⟨⟨fun p => ⟨P.proj (P.ofMiddle p.2, c p.1 (P.height p.2)), hm p⟩, by fun_prop⟩,
      ?_, ?_⟩⟩
    · intro x
      refine Subtype.ext (congrArg (fun s => P.proj (P.ofMiddle x, s)) (Subtype.ext ?_))
      change (1 - (0 : ℝ)) * (1 / 2) + 0 * (P.height x : ℝ) = 1 / 2
      ring
    · rintro ⟨x, hx⟩
      obtain ⟨⟨a, s⟩, rfl⟩ := P.surjective x
      refine Subtype.ext ?_
      change P.proj (P.ofMiddle ⟨P.proj (a, s), hx⟩, c 1 (P.height (P.proj (a, s)))) =
        P.proj (a, s)
      rw [ofMiddle_apply, height_proj]
      refine congrArg (fun s => P.proj (a, s)) (Subtype.ext ?_)
      change (1 - (1 : ℝ)) * (1 / 2) + 1 * (s : ℝ) = s
      ring

omit [T2Space S₁] in
theorem proj_half_mem (a : T) (t : I) : ∃ h, P.proj (a, ⟨t * (1 / 2), h⟩) ∈ P.lower := by
  refine ⟨⟨by have := t.2.1; positivity, by linarith [t.2.2]⟩,
    (congrArg Subtype.val (P.height_proj _ _)).trans_lt ?_⟩
  change (t : ℝ) * (1 / 2) < 2 / 3
  linarith [t.2.2]

theorem homotopic_lower : (P.lowerEquiv.toFun.comp α).Homotopic
    ((ContinuousMap.inclusion inter_subset_left : C((P.lower ∩ P.upper : Set X), P.lower)).comp
      P.middleEquiv.toFun) := by
  refine ⟨⟨⟨fun p => ⟨P.proj (p.2, ⟨p.1 * (1 / 2), (P.proj_half_mem p.2 p.1).1⟩),
    (P.proj_half_mem p.2 p.1).2⟩, by fun_prop⟩, ?_, ?_⟩⟩
  · intro a
    refine Subtype.ext (Eq.trans ?_ (P.end₀_apply a).symm)
    exact congrArg (fun s => P.proj (a, s)) (Subtype.ext (zero_mul _))
  · intro a
    exact Subtype.ext (congrArg (fun s => P.proj (a, s)) (Subtype.ext (one_mul _)))

variable [T2Space S₂]

/-- The inclusion `S₂ → X`, `β(a) ↦ π(a, 1)`. -/
def end₁ : C(S₂, X) := P.symm.end₀

omit [T2Space S₁] [T2Space X] in
theorem end₁_apply (a : T) : P.end₁ (β a) = P.proj (a, 1) :=
  (P.symm.end₀_apply a).trans (congrArg (fun s => P.proj (a, s)) unitInterval.symm_zero)

/-- **The upper part contracts onto `S₂`.** -/
def upperEquiv : ContinuousMap.HomotopyEquiv S₂ P.upper :=
  P.symm.lowerEquiv.trans (Homeomorph.setCongr P.symm_lower).toHomotopyEquiv

omit [T2Space S₁] in
theorem homotopic_upper : (P.upperEquiv.toFun.comp β).Homotopic
    ((ContinuousMap.inclusion inter_subset_right : C((P.lower ∩ P.upper : Set X), P.upper)).comp
      P.middleEquiv.toFun) := by
  let c : C(P.symm.lower, P.upper) :=
    ⟨Homeomorph.setCongr P.symm_lower, (Homeomorph.setCongr P.symm_lower).continuous⟩
  have h : (c.comp (P.symm.lowerEquiv.toFun.comp β)).Homotopic (c.comp
      ((ContinuousMap.inclusion inter_subset_left : C((P.symm.lower ∩ P.symm.upper : Set X),
        P.symm.lower)).comp P.symm.middleEquiv.toFun)) :=
    (ContinuousMap.Homotopic.refl c).comp P.symm.homotopic_lower
  have e : (ContinuousMap.inclusion inter_subset_right :
      C((P.lower ∩ P.upper : Set X), P.upper)).comp P.middleEquiv.toFun =
        c.comp ((ContinuousMap.inclusion inter_subset_left : C((P.symm.lower ∩ P.symm.upper :
          Set X), P.symm.lower)).comp P.symm.middleEquiv.toFun) := by
    refine ContinuousMap.ext fun a => Subtype.ext ?_
    change P.proj (a, half) = P.proj (a, σ half)
    refine congrArg (fun s => P.proj (a, s)) (Subtype.ext ?_)
    rw [unitInterval.coe_symm_eq]
    norm_num [half]
  rw [e]
  exact h

open IntegralHomology

/-- **Mayer–Vietoris for a double mapping cylinder**, exactness at `H_q(S₁) ⊕ H_q(S₂)`: classes `x`
of `S₁` and `y` of `S₂` have the same image in `X` if and only if `x = α_* a` and `y = β_* a` for
some `a ∈ H_q(T)`. -/
theorem push_end₀_eq_push_end₁_iff (q : ℕ) (x : IntegralHomology q S₁)
    (y : IntegralHomology q S₂) :
    push q P.end₀ x = push q P.end₁ y ↔ ∃ a, push q α a = x ∧ push q β a = y :=
  push_eq_push_iff P.isOpen_lower P.isOpen_upper P.lower_union_upper P.lowerEquiv P.upperEquiv
    P.middleEquiv P.homotopic_lower P.homotopic_upper q x y

/-- **Mayer–Vietoris for a double mapping cylinder**, the connecting homomorphism
`δ : H_{q+1}(X) → H_q(T)`: its image is `ker α_* ∩ ker β_*`, its kernel is the sum of the images of
`H_{q+1}(S₁)` and `H_{q+1}(S₂)`. -/
theorem exists_connecting (q : ℕ) :
    ∃ δ : IntegralHomology (q + 1) X →+ IntegralHomology q T,
      (∀ a, (∃ z, δ z = a) ↔ push q α a = 0 ∧ push q β a = 0) ∧
      ∀ z, δ z = 0 ↔ ∃ x y, push (q + 1) P.end₀ x + push (q + 1) P.end₁ y = z :=
  IntegralHomology.exists_connecting P.isOpen_lower P.isOpen_upper P.lower_union_upper
    P.lowerEquiv P.upperEquiv P.middleEquiv P.homotopic_lower P.homotopic_upper q

include P

/-- **Connectivity of a double mapping cylinder**: if `S₁` and `S₂` are `m`-connected and `T` is
`(m - 1)`-connected, then `X` is `m`-connected. -/
theorem isConnBelow {m : ℕ} (h₁ : IsConnBelow (m + 1) S₁) (h₂ : IsConnBelow (m + 1) S₂)
    (h : IsConnBelow m T) : IsConnBelow (m + 1) X :=
  isConnBelow_of_isOpen_cover P.isOpen_lower P.isOpen_upper P.lower_union_upper
    ((IsConnBelow.homotopyEquiv_iff P.lowerEquiv _).1 h₁)
    ((IsConnBelow.homotopyEquiv_iff P.upperEquiv _).1 h₂)
    ((IsConnBelow.homotopyEquiv_iff P.middleEquiv _).1 h)

/-- **A double mapping cylinder is simply connected** if the two ends are simply connected and the
middle is path connected. -/
theorem simplyConnectedSpace [SimplyConnectedSpace S₁] [SimplyConnectedSpace S₂]
    [PathConnectedSpace T] : SimplyConnectedSpace X :=
  isConnBelow_two_iff_simplyConnectedSpace.1 (P.isConnBelow
    (isConnBelow_two_iff_simplyConnectedSpace.2 inferInstance)
    (isConnBelow_two_iff_simplyConnectedSpace.2 inferInstance)
    ((isConnBelow_one_iff T).2 ⟨inferInstance, inferInstance⟩))

end CylinderPresentation

end TopComb
