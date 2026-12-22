module

public import TopComb.Cech.MappingCylinder

/-!
# Attaching a mapping cylinder

Let `i : A → E` be a map (in the applications the inclusion of a closed subspace) and
`ψ : A → Y` a map. The space `E ∪_A M_ψ` is the union of `E` and the mapping cylinder `M_ψ`
(`TauCeti.MappingCylinder ψ`, the cylinder `[0, 1] × A` glued to `Y` along `(1, a) ↦ ψ a`),
glued by `i a ∼ [0, a]`: this is the space `E(ρ) ∪ M_ψ` of G. E. Bredon, *Introduction to
Compact Transformation Groups* (Academic Press, 1972), Section V.5 (p. 247), where `E(ρ|B₁)` is
identified with the top of `M_ψ`.

The type `TopComb.CylinderAttach i ψ` is the disjoint union of `E` and of the points of `M_ψ`
off the face `[0, A]`, with the quotient topology of `TopComb.CylinderAttach.toAttach`:
`E ⊕ M_ψ → E ∪_A M_ψ`.

* `CylinderAttach.inlMap`, `CylinderAttach.cylMap`, with `cylMap_incl`: the two parts;
  `CylinderAttach.lift`: maps out of `E ∪_A M_ψ` from compatible maps on `E` and on `M_ψ`;
* `CylinderAttach.height`: the height in `M_ψ`, `0` on `E`;
* `CylinderAttach.t2Space`: for Hausdorff `E`, `A` and `Y`, the space is Hausdorff (the collar
  `[0, 1/2) × A` of the face separates points of `E`);
* the action `g • e = g e`, `g • [t, a] = [t, g a]`, `g • y = g y` for equivariant `i` and `ψ`
  (`CylinderAttach.instMulAction`), continuous for a locally compact group.
-/

@[expose] public section

noncomputable section

open Set Topology Function MulAction TauCeti TauCeti.MappingCylinder unitInterval

namespace TopComb

variable {A E Y : Type*} [TopologicalSpace A] [TopologicalSpace E] [TopologicalSpace Y]

/-- **The space `E ∪_A M_ψ`** for maps `i : A → E` and `ψ : A → Y`: the disjoint union of `E`
and the points of the mapping cylinder `M_ψ` off the face `[0, A]`. -/
def CylinderAttach (_i : C(A, E)) (ψ : C(A, Y)) : Type _ :=
  E ⊕ {m : MappingCylinder ψ // m ∉ range (incl ψ)}

namespace CylinderAttach

variable (i : C(A, E)) (ψ : C(A, Y))

open Classical in
/-- The identification `E ⊕ M_ψ → E ∪_A M_ψ`: `[0, a] ↦ i a`. -/
def toAttach : E ⊕ MappingCylinder ψ → CylinderAttach i ψ
  | .inl e => .inl e
  | .inr m => if h : m ∈ range (incl ψ) then .inl (i h.choose) else .inr ⟨m, h⟩

instance : TopologicalSpace (CylinderAttach i ψ) :=
  TopologicalSpace.coinduced (toAttach i ψ) inferInstance

variable {i ψ}

theorem toAttach_inl (e : E) : toAttach i ψ (.inl e) = .inl e :=
  rfl

theorem toAttach_inr_incl (a : A) : toAttach i ψ (.inr (incl ψ a)) = .inl (i a) := by
  have h : incl ψ a ∈ range (incl ψ) := ⟨a, rfl⟩
  exact (dite_eq_left h).trans
    (congrArg (fun a => Sum.inl (i a)) (isClosedEmbedding_incl.injective h.choose_spec))

theorem toAttach_inr_of_notMem {m : MappingCylinder ψ} (h : m ∉ range (incl ψ)) :
    toAttach i ψ (.inr m) = .inr ⟨m, h⟩ :=
  dite_eq_right h

theorem surjective_toAttach : Surjective (toAttach i ψ) := by
  rintro (e | ⟨m, hm⟩)
  · exact ⟨.inl e, rfl⟩
  · exact ⟨.inr m, toAttach_inr_of_notMem hm⟩

theorem isQuotientMap_toAttach : IsQuotientMap (toAttach i ψ) :=
  { eq_coinduced := rfl, surjective := surjective_toAttach }

theorem continuous_toAttach : Continuous (toAttach i ψ) :=
  isQuotientMap_toAttach.continuous

variable (i ψ) in
/-- The map `E → E ∪_A M_ψ`. -/
def inlMap : C(E, CylinderAttach i ψ) :=
  ⟨fun e => toAttach i ψ (.inl e), continuous_toAttach.comp continuous_inl⟩

variable (i ψ) in
/-- The map `M_ψ → E ∪_A M_ψ`. -/
def cylMap : C(MappingCylinder ψ, CylinderAttach i ψ) :=
  ⟨fun m => toAttach i ψ (.inr m), continuous_toAttach.comp continuous_inr⟩

theorem inlMap_apply (e : E) : inlMap i ψ e = .inl e :=
  rfl

theorem cylMap_apply (m : MappingCylinder ψ) : cylMap i ψ m = toAttach i ψ (.inr m) :=
  rfl

/-- The face `[0, a]` of `M_ψ` is identified with `i a`. -/
theorem cylMap_incl (a : A) : cylMap i ψ (incl ψ a) = inlMap i ψ (i a) :=
  toAttach_inr_incl a

theorem cylMap_mkCyl_zero (a : A) : cylMap i ψ (mkCyl ψ (0, a)) = inlMap i ψ (i a) := by
  rw [← incl_apply]
  exact toAttach_inr_incl a

theorem cylMap_of_notMem {m : MappingCylinder ψ} (h : m ∉ range (incl ψ)) :
    cylMap i ψ m = .inr ⟨m, h⟩ :=
  toAttach_inr_of_notMem h

theorem injective_inlMap : Injective (inlMap i ψ) := fun _ _ h => Sum.inl_injective h

/-- **Induction on the points of `E ∪_A M_ψ`**: every point is a point of `E` or of `M_ψ`. -/
@[elab_as_elim]
theorem ind {p : CylinderAttach i ψ → Prop} (inl : ∀ e, p (inlMap i ψ e))
    (cyl : ∀ m, p (cylMap i ψ m)) (w : CylinderAttach i ψ) : p w := by
  obtain ⟨x, rfl⟩ := surjective_toAttach w
  rcases x with e | m
  · exact inl e
  · exact cyl m

/-- A point `[t, a]` with `t > 0`, or a point of the base, is not a point of `E`. -/
theorem cylMap_ne_inlMap {m : MappingCylinder ψ} (h : m ∉ range (incl ψ)) (e : E) :
    cylMap i ψ m ≠ inlMap i ψ e := by
  rw [cylMap_of_notMem h]
  exact Sum.inr_ne_inl

theorem cylMap_injOn :
    InjOn (cylMap i ψ) (range (incl ψ))ᶜ := fun m hm m' hm' h => by
  rw [cylMap_of_notMem hm, cylMap_of_notMem hm'] at h
  exact congrArg Subtype.val (Sum.inr_injective h)

/-- Points of the face are not points `[t, a]` with `t > 0` or points of the base. -/
theorem notMem_range_incl_iff {m : MappingCylinder ψ} :
    m ∉ range (incl ψ) ↔ 0 < TopComb.MappingCylinder.height ψ m := by
  constructor
  · intro h
    by_contra h0
    have h0 : TopComb.MappingCylinder.height ψ m = 0 := le_antisymm (not_lt.1 h0) bot_le
    rcases TopComb.MappingCylinder.eq_mkBase_or_eq_mkCyl m with ⟨y, rfl⟩ | ⟨⟨t, a⟩, -, rfl⟩
    · rw [TopComb.MappingCylinder.height_mkBase] at h0
      exact one_ne_zero h0
    · rw [TopComb.MappingCylinder.height_mkCyl] at h0
      subst h0
      exact h ⟨a, incl_apply a⟩
  · rintro h ⟨a, rfl⟩
    rw [incl_apply, TopComb.MappingCylinder.height_mkCyl] at h
    exact lt_irrefl _ h

section Lift

variable {Z : Type*}

/-- The map out of `E ∪_A M_ψ` of compatible maps `g₁ : E → Z` and `g₂ : M_ψ → Z`. -/
def liftFun (g₁ : E → Z) (g₂ : MappingCylinder ψ → Z) : CylinderAttach i ψ → Z
  | .inl e => g₁ e
  | .inr m => g₂ m.1

theorem liftFun_toAttach {g₁ : E → Z} {g₂ : MappingCylinder ψ → Z}
    (h : ∀ a, g₂ (incl ψ a) = g₁ (i a)) (x : E ⊕ MappingCylinder ψ) :
    liftFun g₁ g₂ (toAttach i ψ x) = Sum.elim g₁ g₂ x := by
  rcases x with e | m
  · rfl
  · by_cases hm : m ∈ range (incl ψ)
    · obtain ⟨a, rfl⟩ := hm
      rw [toAttach_inr_incl]
      exact (h a).symm
    · rw [toAttach_inr_of_notMem hm]
      rfl

variable [TopologicalSpace Z]

/-- **Maps out of `E ∪_A M_ψ`**: compatible maps `g₁ : E → Z` and `g₂ : M_ψ → Z`
(`g₂ [0, a] = g₁ (i a)`) define a map `E ∪_A M_ψ → Z`. -/
def lift (g₁ : C(E, Z)) (g₂ : C(MappingCylinder ψ, Z)) (h : ∀ a, g₂ (incl ψ a) = g₁ (i a)) :
    C(CylinderAttach i ψ, Z) where
  toFun := liftFun g₁ g₂
  continuous_toFun := by
    rw [isQuotientMap_toAttach.continuous_iff]
    have : liftFun (i := i) g₁ g₂ ∘ toAttach i ψ = Sum.elim g₁ g₂ :=
      funext (liftFun_toAttach h)
    rw [this]
    exact g₁.continuous.sumElim g₂.continuous

@[simp]
theorem lift_inlMap {g₁ : C(E, Z)} {g₂ : C(MappingCylinder ψ, Z)}
    (h : ∀ a, g₂ (incl ψ a) = g₁ (i a)) (e : E) : lift g₁ g₂ h (inlMap i ψ e) = g₁ e :=
  rfl

@[simp]
theorem lift_cylMap {g₁ : C(E, Z)} {g₂ : C(MappingCylinder ψ, Z)}
    (h : ∀ a, g₂ (incl ψ a) = g₁ (i a)) (m : MappingCylinder ψ) :
    lift g₁ g₂ h (cylMap i ψ m) = g₂ m :=
  liftFun_toAttach h (.inr m)

theorem hom_ext {F F' : C(CylinderAttach i ψ, Z)} (h₁ : ∀ e, F (inlMap i ψ e) = F' (inlMap i ψ e))
    (h₂ : ∀ m, F (cylMap i ψ m) = F' (cylMap i ψ m)) : F = F' :=
  ContinuousMap.ext fun w => by
    induction w using ind with
    | inl e => exact h₁ e
    | cyl m => exact h₂ m

end Lift

variable (i ψ) in
/-- **The height** in `E ∪_A M_ψ`: the height in `M_ψ` (`[t, a] ↦ t`, `1` on the base) and `0`
on `E`. -/
def height : C(CylinderAttach i ψ, I) :=
  lift (ContinuousMap.const E 0) (TopComb.MappingCylinder.height ψ) fun a => by
    rw [incl_apply, TopComb.MappingCylinder.height_mkCyl]
    rfl

@[simp]
theorem height_inlMap (e : E) : height i ψ (inlMap i ψ e) = 0 :=
  rfl

@[simp]
theorem height_cylMap (m : MappingCylinder ψ) :
    height i ψ (cylMap i ψ m) = TopComb.MappingCylinder.height ψ m :=
  lift_cylMap _ m

/-! ### Open sets -/

theorem isOpen_iff {S : Set (CylinderAttach i ψ)} :
    IsOpen S ↔ IsOpen (inlMap i ψ ⁻¹' S) ∧ IsOpen (cylMap i ψ ⁻¹' S) := by
  rw [← isQuotientMap_toAttach.isOpen_preimage, isOpen_sum_iff]
  rfl

/-- The part of `E ∪_A M_ψ` coming from an open set `U` of `M_ψ` off the face is open. -/
theorem isOpen_image_cylMap {U : Set (MappingCylinder ψ)} (hU : IsOpen U)
    (hUf : U ⊆ (range (incl ψ))ᶜ) : IsOpen (cylMap i ψ '' U) := by
  rw [isOpen_iff]
  constructor
  · convert isOpen_empty using 1
    ext e
    simp only [mem_preimage, mem_image, mem_empty_iff_false, iff_false, not_exists, not_and]
    exact fun m hm => cylMap_ne_inlMap (hUf hm) e
  · convert hU using 1
    ext m
    refine ⟨?_, fun hm => ⟨m, hm, rfl⟩⟩
    rintro ⟨m', hm', he⟩
    by_cases hm : m ∈ range (incl ψ)
    · obtain ⟨a, rfl⟩ := hm
      rw [cylMap_incl] at he
      exact absurd he (cylMap_ne_inlMap (hUf hm') _)
    · rw [cylMap_injOn (hUf hm') hm he] at hm'
      exact hm'

/-- **The collar of `E`**: for an open set `U` of `E`, the union of `U` and of the points
`[t, a]` with `t < 1/2` and `i a ∈ U` is open. -/
theorem isOpen_collar {U : Set E} (hU : IsOpen U) :
    IsOpen (inlMap i ψ '' U ∪ cylMap i ψ '' (mkCyl ψ ''
      ({p : I × A | (p.1 : ℝ) < 1 / 2} ∩ Prod.snd ⁻¹' (i ⁻¹' U)))) := by
  set V : Set (I × A) := {p : I × A | (p.1 : ℝ) < 1 / 2} ∩ Prod.snd ⁻¹' (i ⁻¹' U)
  have hV : IsOpen V := (isOpen_lt (continuous_subtype_val.comp continuous_fst)
    continuous_const).inter ((hU.preimage i.continuous).preimage continuous_snd)
  have hV1 : ∀ p ∈ V, (p.1 : ℝ) < 1 := fun p hp => hp.1.trans (by norm_num)
  rw [isOpen_iff]
  constructor
  · convert hU using 1
    ext e
    refine ⟨?_, fun he => Or.inl ⟨e, he, rfl⟩⟩
    rintro (⟨e', he', h⟩ | ⟨m, ⟨p, hp, rfl⟩, h⟩)
    · rw [injective_inlMap h] at he'
      exact he'
    · obtain ⟨t, a⟩ := p
      by_cases ht : t = 0
      · subst ht
        rw [cylMap_mkCyl_zero] at h
        rw [← injective_inlMap h]
        exact hp.2
      · have hm : mkCyl ψ (t, a) ∉ range (incl ψ) := by
          rw [notMem_range_incl_iff, TopComb.MappingCylinder.height_mkCyl]
          exact lt_of_le_of_ne bot_le (Ne.symm ht)
        exact absurd h (cylMap_ne_inlMap hm e)
  · convert TopComb.MappingCylinder.isOpen_image_mkCyl hV hV1 using 1
    ext m
    refine ⟨?_, fun hm => Or.inr ⟨m, hm, rfl⟩⟩
    rintro (⟨e, he, h⟩ | ⟨m', hm', h⟩)
    · by_cases hm : m ∈ range (incl ψ)
      · obtain ⟨a, rfl⟩ := hm
        rw [cylMap_incl] at h
        refine ⟨(0, a), ⟨by norm_num, ?_⟩, (incl_apply a).symm⟩
        rw [mem_preimage, mem_preimage, ← injective_inlMap h]
        exact he
      · exact absurd h.symm (cylMap_ne_inlMap hm e)
    · by_cases hm : m ∈ range (incl ψ)
      · obtain ⟨a, rfl⟩ := hm
        obtain ⟨⟨t, a'⟩, hp, rfl⟩ := hm'
        by_cases ht : t = 0
        · subst ht
          rw [cylMap_mkCyl_zero, cylMap_incl] at h
          refine ⟨(0, a), ⟨by norm_num, ?_⟩, (incl_apply a).symm⟩
          rw [mem_preimage, mem_preimage, ← injective_inlMap h]
          exact hp.2
        · have hm : mkCyl ψ (t, a') ∉ range (incl ψ) := by
            rw [notMem_range_incl_iff, TopComb.MappingCylinder.height_mkCyl]
            exact lt_of_le_of_ne bot_le (Ne.symm ht)
          rw [cylMap_incl] at h
          exact absurd h (cylMap_ne_inlMap hm _)
      · have hm'f : m' ∉ range (incl ψ) := by
          intro hm'f
          obtain ⟨a, rfl⟩ := hm'f
          rw [cylMap_incl] at h
          exact cylMap_ne_inlMap hm _ h.symm
        rw [← cylMap_injOn hm'f hm h]
        exact hm'

/-! ### Separation -/

/-- **`E ∪_A M_ψ` is Hausdorff** for Hausdorff `E`, `A` and `Y`. -/
instance t2Space [T2Space E] [T2Space A] [T2Space Y] : T2Space (CylinderAttach i ψ) := by
  refine ⟨fun w₁ w₂ hne => ?_⟩
  have hsep : ∀ {U V : Set E}, IsOpen U → IsOpen V → Disjoint U V →
      Disjoint (inlMap i ψ '' U ∪ cylMap i ψ '' (mkCyl ψ ''
        ({p : I × A | (p.1 : ℝ) < 1 / 2} ∩ Prod.snd ⁻¹' (i ⁻¹' U))))
      (inlMap i ψ '' V ∪ cylMap i ψ '' (mkCyl ψ ''
        ({p : I × A | (p.1 : ℝ) < 1 / 2} ∩ Prod.snd ⁻¹' (i ⁻¹' V)))) := by
    intro U V _ _ hUV
    rw [Set.disjoint_left]
    rintro w (⟨e, he, rfl⟩ | ⟨m, ⟨⟨t, a⟩, hp, rfl⟩, rfl⟩) hw
    · rcases hw with ⟨e', he', h⟩ | ⟨m', ⟨⟨t', a'⟩, hp', rfl⟩, h⟩
      · rw [injective_inlMap h] at he'
        exact Set.disjoint_left.1 hUV he he'
      · by_cases ht : t' = 0
        · subst ht
          rw [cylMap_mkCyl_zero] at h
          have hp'' : i a' ∈ V := hp'.2
          rw [injective_inlMap h] at hp''
          exact Set.disjoint_left.1 hUV he hp''
        · have hm : mkCyl ψ (t', a') ∉ range (incl ψ) := by
            rw [notMem_range_incl_iff, TopComb.MappingCylinder.height_mkCyl]
            exact lt_of_le_of_ne bot_le (Ne.symm ht)
          exact cylMap_ne_inlMap hm e h
    · have hpU : i a ∈ U := hp.2
      rcases hw with ⟨e', he', h⟩ | ⟨m', ⟨⟨t', a'⟩, hp', rfl⟩, h⟩
      · by_cases ht : t = 0
        · subst ht
          rw [cylMap_mkCyl_zero] at h
          rw [injective_inlMap h] at he'
          exact Set.disjoint_left.1 hUV hpU he'
        · have hm : mkCyl ψ (t, a) ∉ range (incl ψ) := by
            rw [notMem_range_incl_iff, TopComb.MappingCylinder.height_mkCyl]
            exact lt_of_le_of_ne bot_le (Ne.symm ht)
          exact cylMap_ne_inlMap hm e' h.symm
      · have hpV : i a' ∈ V := hp'.2
        by_cases ht : t = 0
        · subst ht
          by_cases ht' : t' = 0
          · subst ht'
            rw [cylMap_mkCyl_zero, cylMap_mkCyl_zero] at h
            rw [injective_inlMap h] at hpV
            exact Set.disjoint_left.1 hUV hpU hpV
          · have hm : mkCyl ψ (t', a') ∉ range (incl ψ) := by
              rw [notMem_range_incl_iff, TopComb.MappingCylinder.height_mkCyl]
              exact lt_of_le_of_ne bot_le (Ne.symm ht')
            rw [cylMap_mkCyl_zero] at h
            exact cylMap_ne_inlMap (i := i) hm _ h
        · have hm : mkCyl ψ (t, a) ∉ range (incl ψ) := by
            rw [notMem_range_incl_iff, TopComb.MappingCylinder.height_mkCyl]
            exact lt_of_le_of_ne bot_le (Ne.symm ht)
          by_cases ht' : t' = 0
          · subst ht'
            rw [cylMap_mkCyl_zero] at h
            exact cylMap_ne_inlMap (i := i) hm _ h.symm
          · have hm' : mkCyl ψ (t', a') ∉ range (incl ψ) := by
              rw [notMem_range_incl_iff, TopComb.MappingCylinder.height_mkCyl]
              exact lt_of_le_of_ne bot_le (Ne.symm ht')
            have := TopComb.MappingCylinder.eq_of_mkCyl_eq (f := ψ) (p := (t, a))
              (hp.1.trans (by norm_num)) (cylMap_injOn hm' hm h)
            obtain ⟨-, rfl⟩ := Prod.ext_iff.1 this
            exact Set.disjoint_left.1 hUV hpU hpV
  induction w₁ using ind with
  | inl e₁ =>
    induction w₂ using ind with
    | inl e₂ =>
      have he : e₁ ≠ e₂ := fun h => hne (h ▸ rfl)
      obtain ⟨U, V, hU, hV, heU, heV, hUV⟩ := t2_separation he
      exact ⟨_, _, isOpen_collar hU, isOpen_collar hV, Or.inl ⟨e₁, heU, rfl⟩,
        Or.inl ⟨e₂, heV, rfl⟩, hsep hU hV hUV⟩
    | cyl m₂ =>
      by_cases hm₂ : m₂ ∈ range (incl ψ)
      · obtain ⟨a₂, rfl⟩ := hm₂
        rw [cylMap_incl] at hne ⊢
        have he : e₁ ≠ i a₂ := fun h => hne (h ▸ rfl)
        obtain ⟨U, V, hU, hV, heU, heV, hUV⟩ := t2_separation he
        exact ⟨_, _, isOpen_collar hU, isOpen_collar hV, Or.inl ⟨e₁, heU, rfl⟩,
          Or.inl ⟨i a₂, heV, rfl⟩, hsep hU hV hUV⟩
      · have h : height i ψ (inlMap i ψ e₁) ≠ height i ψ (cylMap i ψ m₂) := by
          rw [height_inlMap, height_cylMap]
          exact (notMem_range_incl_iff.1 hm₂).ne
        obtain ⟨U, V, hU, hV, hU', hV', hUV⟩ := t2_separation h
        exact ⟨_, _, hU.preimage (height i ψ).continuous, hV.preimage (height i ψ).continuous,
          hU', hV', hUV.preimage _⟩
  | cyl m₁ =>
    by_cases hm₁ : m₁ ∈ range (incl ψ)
    · obtain ⟨a₁, rfl⟩ := hm₁
      rw [cylMap_incl] at hne ⊢
      induction w₂ using ind with
      | inl e₂ =>
        have he : i a₁ ≠ e₂ := fun h => hne (h ▸ rfl)
        obtain ⟨U, V, hU, hV, heU, heV, hUV⟩ := t2_separation he
        exact ⟨_, _, isOpen_collar hU, isOpen_collar hV, Or.inl ⟨i a₁, heU, rfl⟩,
          Or.inl ⟨e₂, heV, rfl⟩, hsep hU hV hUV⟩
      | cyl m₂ =>
        by_cases hm₂ : m₂ ∈ range (incl ψ)
        · obtain ⟨a₂, rfl⟩ := hm₂
          rw [cylMap_incl] at hne ⊢
          have he : i a₁ ≠ i a₂ := fun h => hne (h ▸ rfl)
          obtain ⟨U, V, hU, hV, heU, heV, hUV⟩ := t2_separation he
          exact ⟨_, _, isOpen_collar hU, isOpen_collar hV, Or.inl ⟨i a₁, heU, rfl⟩,
            Or.inl ⟨i a₂, heV, rfl⟩, hsep hU hV hUV⟩
        · have h : height i ψ (inlMap i ψ (i a₁)) ≠ height i ψ (cylMap i ψ m₂) := by
            rw [height_inlMap, height_cylMap]
            exact (notMem_range_incl_iff.1 hm₂).ne
          obtain ⟨U, V, hU, hV, hU', hV', hUV⟩ := t2_separation h
          exact ⟨_, _, hU.preimage (height i ψ).continuous,
            hV.preimage (height i ψ).continuous, hU', hV', hUV.preimage _⟩
    · induction w₂ using ind with
      | inl e₂ =>
        have h : height i ψ (cylMap i ψ m₁) ≠ height i ψ (inlMap i ψ e₂) := by
          rw [height_inlMap, height_cylMap]
          exact (notMem_range_incl_iff.1 hm₁).ne'
        obtain ⟨U, V, hU, hV, hU', hV', hUV⟩ := t2_separation h
        exact ⟨_, _, hU.preimage (height i ψ).continuous, hV.preimage (height i ψ).continuous,
          hU', hV', hUV.preimage _⟩
      | cyl m₂ =>
        by_cases hm₂ : m₂ ∈ range (incl ψ)
        · obtain ⟨a₂, rfl⟩ := hm₂
          rw [cylMap_incl] at hne ⊢
          have h : height i ψ (cylMap i ψ m₁) ≠ height i ψ (inlMap i ψ (i a₂)) := by
            rw [height_inlMap, height_cylMap]
            exact (notMem_range_incl_iff.1 hm₁).ne'
          obtain ⟨U, V, hU, hV, hU', hV', hUV⟩ := t2_separation h
          exact ⟨_, _, hU.preimage (height i ψ).continuous,
            hV.preimage (height i ψ).continuous, hU', hV', hUV.preimage _⟩
        · have hm : m₁ ≠ m₂ := fun h => hne (h ▸ rfl)
          obtain ⟨U, V, hU, hV, hmU, hmV, hUV⟩ := t2_separation hm
          have hf : IsOpen ((range (incl ψ))ᶜ : Set (MappingCylinder ψ)) :=
            isClosed_range_incl.isOpen_compl
          exact ⟨_, _, isOpen_image_cylMap (hU.inter hf) inter_subset_right,
            isOpen_image_cylMap (hV.inter hf) inter_subset_right, ⟨m₁, ⟨hmU, hm₁⟩, rfl⟩,
            ⟨m₂, ⟨hmV, hm₂⟩, rfl⟩, by
              rw [Set.disjoint_left]
              rintro w ⟨m, hm, rfl⟩ ⟨m', hm', h⟩
              rw [cylMap_injOn hm'.2 hm.2 h] at hm'
              exact Set.disjoint_left.1 hUV hm.1 hm'.1⟩

/-! ### The action -/

section Action

variable {G : Type*} [Group G] [MulAction G A] [MulAction G E] [MulAction G Y]
  [ContinuousConstSMul G A] [ContinuousConstSMul G Y]
  {i : C(A, E)} (hi : ∀ (g : G) a, i (g • a) = g • i a) {φ : EquivariantMap G A Y}

theorem smul_notMem_range_incl (g : G) {m : MappingCylinder φ.toContinuousMap}
    (h : m ∉ range (incl φ.toContinuousMap)) : g • m ∉ range (incl φ.toContinuousMap) := by
  rintro ⟨a, ha⟩
  refine h ⟨g⁻¹ • a, ?_⟩
  rw [TopComb.MappingCylinder.incl_smul, ha, inv_smul_smul]

/-- The translation by `g` of `E ∪_A M_φ`. -/
def smulFun (g : G) : CylinderAttach i φ.toContinuousMap → CylinderAttach i φ.toContinuousMap
  | .inl e => .inl (g • e)
  | .inr m => .inr ⟨g • m.1, smul_notMem_range_incl g m.2⟩

/-- **The action on `E ∪_A M_φ`** of `G`, for equivariant `i` and `φ`: `g • e = g e` on `E` and
`g • [t, a] = [t, g a]`, `g • y = g y` on `M_φ`. -/
instance instMulAction : MulAction G (CylinderAttach i φ.toContinuousMap) where
  smul := smulFun
  one_smul w := by
    rcases w with e | ⟨m, hm⟩
    · exact congrArg Sum.inl (one_smul G e)
    · exact congrArg Sum.inr (Subtype.ext (one_smul G m))
  mul_smul g g' w := by
    rcases w with e | ⟨m, hm⟩
    · exact congrArg Sum.inl (mul_smul g g' e)
    · exact congrArg Sum.inr (Subtype.ext (mul_smul g g' m))

@[simp]
theorem smul_inlMap (g : G) (e : E) :
    g • inlMap i φ.toContinuousMap e = inlMap i φ.toContinuousMap (g • e) :=
  rfl

include hi in
@[simp]
theorem smul_cylMap (g : G) (m : MappingCylinder φ.toContinuousMap) :
    g • cylMap i φ.toContinuousMap m = cylMap i φ.toContinuousMap (g • m) := by
  by_cases hm : m ∈ range (incl φ.toContinuousMap)
  · obtain ⟨a, rfl⟩ := hm
    rw [cylMap_incl, smul_inlMap, ← TopComb.MappingCylinder.incl_smul, cylMap_incl, hi]
  · rw [cylMap_of_notMem hm, cylMap_of_notMem (smul_notMem_range_incl g hm)]
    rfl

include hi in
theorem smul_toAttach (g : G) (x : E ⊕ MappingCylinder φ.toContinuousMap) :
    g • toAttach i φ.toContinuousMap x =
      toAttach i φ.toContinuousMap (Sum.map (g • ·) (g • ·) x) := by
  rcases x with e | m
  · rfl
  · exact smul_cylMap hi g m

theorem stabilizer_mkCyl_of_lt {t : I} (ht : (t : ℝ) < 1) (a : A) :
    stabilizer G (mkCyl φ.toContinuousMap (t, a)) = stabilizer G a := by
  ext g
  rw [mem_stabilizer_iff, mem_stabilizer_iff, TopComb.MappingCylinder.smul_mkCyl]
  constructor
  · intro h
    exact congrArg Prod.snd (TopComb.MappingCylinder.eq_of_mkCyl_eq (p := (t, a)) ht h)
  · intro h
    rw [h]

theorem stabilizer_mkBase (y : Y) :
    stabilizer G (mkBase φ.toContinuousMap y) = stabilizer G y := by
  ext g
  rw [mem_stabilizer_iff, mem_stabilizer_iff, TopComb.MappingCylinder.smul_mkBase, mkBase_inj]

theorem stabilizer_inlMap (e : E) :
    stabilizer G (inlMap i φ.toContinuousMap e) = stabilizer G e := by
  ext g
  rw [mem_stabilizer_iff, mem_stabilizer_iff, smul_inlMap]
  exact injective_inlMap.eq_iff

include hi in
theorem stabilizer_cylMap (hinj : Injective i) (m : MappingCylinder φ.toContinuousMap) :
    stabilizer G (cylMap i φ.toContinuousMap m) = stabilizer G m := by
  by_cases hm : m ∈ range (incl φ.toContinuousMap)
  · obtain ⟨a, rfl⟩ := hm
    rw [cylMap_incl, stabilizer_inlMap, incl_apply, stabilizer_mkCyl_of_lt (by simp)]
    ext g
    rw [mem_stabilizer_iff, mem_stabilizer_iff, ← hi]
    exact hinj.eq_iff
  · ext g
    rw [mem_stabilizer_iff, mem_stabilizer_iff, smul_cylMap hi]
    exact ⟨cylMap_injOn (smul_notMem_range_incl g hm) hm, fun h => by rw [h]⟩

variable [TopologicalSpace G]

include hi in
/-- **The action on `E ∪_A M_φ` is continuous** for a locally compact group acting continuously
on `A`, `E` and `Y`. -/
theorem continuousSMul [LocallyCompactSpace G] [ContinuousSMul G A] [ContinuousSMul G E]
    [ContinuousSMul G Y] : ContinuousSMul G (CylinderAttach i φ.toContinuousMap) := by
  refine ⟨isQuotientMap_toAttach.continuous_lift_prod_right ?_⟩
  have h : (fun p : G × (E ⊕ MappingCylinder φ.toContinuousMap) =>
      p.1 • toAttach i φ.toContinuousMap p.2) =
      Sum.elim (fun p : G × E => inlMap i φ.toContinuousMap (p.1 • p.2))
        (fun p : G × MappingCylinder φ.toContinuousMap => cylMap i φ.toContinuousMap (p.1 • p.2)) ∘
        Homeomorph.prodSumDistrib := by
    funext ⟨g, x⟩
    rw [smul_toAttach hi]
    rcases x with e | m <;> rfl
  rw [h]
  exact (((inlMap i _).continuous.comp continuous_smul).sumElim
    ((cylMap i _).continuous.comp continuous_smul)).comp Homeomorph.prodSumDistrib.continuous

end Action

end CylinderAttach

end TopComb
