module

public import TopComb.GCW.HopfTheorem.WeylPair

/-!
# Attaching one orbit type

Let `G` be a finite group, `𝔉` a closed family of subgroups and `H ∉ 𝔉` a subgroup such that every
larger subgroup is in `𝔉`. Then `𝔉' = 𝔉 ∪ (H)` is a closed family, and `X(𝔉') = X(𝔉) ∪ G X^H`. As
in T. tom Dieck, *Transformation Groups*, I(7.4) and p. 122, a `G`-map on `X(𝔉)` and a `WH`-map on
`X^H` which agree on `X(𝔉)^H` have a common extension to a `G`-map on `X(𝔉')`. We need this for maps
and for homotopies, so we include a parameter space `T` with trivial action.

* `TopComb.fixedPointsMap`: the map `f^H : X^H → Y^H`.
* `TopComb.addClass`, `TopComb.IsClosedFamily.addClass`: the family `𝔉 ∪ (H)`.
* `TopComb.exists_glue_fixedPoints`: the common extension.
* `TopComb.IsClosedFamily.induction`: induction over the conjugacy classes, larger groups first.
* `TopComb.aboveFamily`: the closed family of the subgroups larger than a conjugate of `H`.
-/

@[expose] public section

noncomputable section

open Set Topology

namespace TopComb

open RelGCWComplex (isotropyIn)

variable {G : Type} [Group G] {X Y : Type} [MulAction G X] [MulAction G Y]

section FixedMap

variable [TopologicalSpace X] [TopologicalSpace Y]

/-- The map `f^H : X^H → Y^H` of fixed point sets induced by a `G`-map `f`. -/
def fixedPointsMap (f : C(X, Y)) (hf : ∀ (g : G) x, f (g • x) = g • f x) (H : Subgroup G) :
    C(MulAction.fixedPoints H X, MulAction.fixedPoints H Y) :=
  ⟨fun x ↦ ⟨f x, fun h ↦ (hf h x).symm.trans (congrArg f (x.2 h))⟩, by fun_prop⟩

@[simp] theorem coe_fixedPointsMap (f : C(X, Y)) (hf : ∀ (g : G) x, f (g • x) = g • f x)
    (H : Subgroup G) (x : MulAction.fixedPoints H X) :
    (fixedPointsMap f hf H x : Y) = f x :=
  rfl

/-- The map `f^H` is a `WH`-map. -/
theorem fixedPointsMap_smul (f : C(X, Y)) (hf : ∀ (g : G) x, f (g • x) = g • f x)
    (H : Subgroup G) (w : NormalizerQuotient H) (x : MulAction.fixedPoints H X) :
    fixedPointsMap f hf H (w • x) = w • fixedPointsMap f hf H x := by
  induction w using QuotientGroup.induction_on with | H n =>
  exact Subtype.ext (hf n x)

end FixedMap

section Families

/-- The conjugate `g H g⁻¹`. -/
abbrev mapConjSubgroup (g : G) (H : Subgroup G) : Subgroup G := H.map (MulAut.conj g).toMonoidHom

theorem mapConjSubgroup_mul (g h : G) (H : Subgroup G) :
    mapConjSubgroup (g * h) H = mapConjSubgroup g (mapConjSubgroup h H) := by
  rw [mapConjSubgroup, mapConjSubgroup, mapConjSubgroup, Subgroup.map_map, map_mul]
  rfl

theorem mapConjSubgroup_one (H : Subgroup G) : mapConjSubgroup 1 H = H := by
  rw [mapConjSubgroup, map_one]
  exact Subgroup.map_id H

theorem mapConjSubgroup_inv_mapConjSubgroup (g : G) (H : Subgroup G) :
    mapConjSubgroup g⁻¹ (mapConjSubgroup g H) = H := by
  rw [← mapConjSubgroup_mul, inv_mul_cancel, mapConjSubgroup_one]

theorem mapConjSubgroup_mapConjSubgroup_inv (g : G) (H : Subgroup G) :
    mapConjSubgroup g (mapConjSubgroup g⁻¹ H) = H := by
  rw [← mapConjSubgroup_mul, mul_inv_cancel, mapConjSubgroup_one]

theorem mapConjSubgroup_mono (g : G) {H L : Subgroup G} (h : H ≤ L) :
    mapConjSubgroup g H ≤ mapConjSubgroup g L :=
  Subgroup.map_mono h

theorem mapConjSubgroup_lt (g : G) {H L : Subgroup G} (h : H < L) :
    mapConjSubgroup g H < mapConjSubgroup g L :=
  (Subgroup.map_lt_map_iff_of_injective (MulAut.conj g).injective).2 h

/-- The union of a family of subgroups and the conjugacy class of `H`. -/
def addClass (𝔉 : Set (Subgroup G)) (H : Subgroup G) : Set (Subgroup G) :=
  𝔉 ∪ range fun g ↦ mapConjSubgroup g H

theorem mem_addClass_self (𝔉 : Set (Subgroup G)) (H : Subgroup G) : H ∈ addClass 𝔉 H :=
  .inr ⟨1, mapConjSubgroup_one H⟩

variable {𝔉 : Set (Subgroup G)} {H : Subgroup G}

theorem IsClosedFamily.of_conj (h𝔉 : IsClosedFamily 𝔉) {g : G} {L : Subgroup G}
    (h : mapConjSubgroup g L ∈ 𝔉) : L ∈ 𝔉 := by
  rw [← mapConjSubgroup_inv_mapConjSubgroup g L]
  exact h𝔉.conj _ h _

theorem IsClosedFamily.addClass (h𝔉 : IsClosedFamily 𝔉) (hH' : ∀ L, H < L → L ∈ 𝔉) :
    IsClosedFamily (addClass 𝔉 H) where
  conj := by
    rintro L (hL | ⟨g', rfl⟩) g
    · exact .inl (h𝔉.conj L hL g)
    · exact .inr ⟨g * g', mapConjSubgroup_mul g g' H⟩
  mono := by
    rintro L (hL | ⟨g, rfl⟩) L' hLL
    · exact .inl (h𝔉.mono L hL L' hLL)
    · have h1 : H ≤ mapConjSubgroup g⁻¹ L' := by
        have := mapConjSubgroup_mono g⁻¹ hLL
        dsimp only at this
        rwa [mapConjSubgroup_inv_mapConjSubgroup] at this
      rcases h1.eq_or_lt with h2 | h2
      · refine .inr ⟨g, ?_⟩
        change mapConjSubgroup g H = L'
        rw [h2, mapConjSubgroup_mapConjSubgroup_inv]
      · exact .inl (h𝔉.of_conj (hH' _ h2))

theorem mem_isotropyIn_smul_iff (h𝔉 : IsClosedFamily 𝔉) (g : G) (x : X) :
    g • x ∈ isotropyIn (X := X) 𝔉 ↔ x ∈ isotropyIn (X := X) 𝔉 := by
  change MulAction.stabilizer G (g • x) ∈ 𝔉 ↔ MulAction.stabilizer G x ∈ 𝔉
  rw [MulAction.stabilizer_smul_eq_stabilizer_map_conj]
  exact ⟨h𝔉.of_conj, fun h ↦ h𝔉.conj _ h g⟩

/-- `X(𝔉 ∪ (H)) = X(𝔉) ∪ G X^H`. -/
theorem mem_isotropyIn_addClass_iff (h𝔉 : IsClosedFamily 𝔉) (hH' : ∀ L, H < L → L ∈ 𝔉) (x : X) :
    x ∈ isotropyIn (X := X) (TopComb.addClass 𝔉 H) ↔
      x ∈ isotropyIn (X := X) 𝔉 ∨ ∃ g : G, g⁻¹ • x ∈ MulAction.fixedPoints H X := by
  constructor
  · rintro (h | ⟨g, hg⟩)
    · exact .inl h
    · refine .inr ⟨g, fun h ↦ ?_⟩
      have h1 : MulAction.stabilizer G (g⁻¹ • x) = H := by
        rw [MulAction.stabilizer_smul_eq_stabilizer_map_conj]
        change mapConjSubgroup g⁻¹ _ = H
        rw [← hg]
        exact mapConjSubgroup_inv_mapConjSubgroup g H
      exact h1.ge h.2
  · rintro (h | ⟨g, hg⟩)
    · exact .inl h
    · have h1 : g⁻¹ • x ∈ isotropyIn (X := X) (TopComb.addClass 𝔉 H) :=
        (h𝔉.addClass hH').mono H (mem_addClass_self 𝔉 H) _ fun h hh ↦ hg ⟨h, hh⟩
      exact (mem_isotropyIn_smul_iff (h𝔉.addClass hH') _ _).1 h1

/-- **Induction over orbit types** (tom Dieck, p. 122). A property of closed families which holds
for `𝔉₀`, and holds for `𝔉 ∪ (H)` if it holds for `𝔉` and all subgroups larger than `H ∉ 𝔉`
are in `𝔉`, holds for the family of all subgroups. -/
theorem IsClosedFamily.induction [Finite G] {P : Set (Subgroup G) → Prop}
    {𝔉₀ : Set (Subgroup G)} (h𝔉₀ : IsClosedFamily 𝔉₀) (h0 : P 𝔉₀)
    (step : ∀ (𝔉 : Set (Subgroup G)) (H : Subgroup G), IsClosedFamily 𝔉 → H ∉ 𝔉 →
      (∀ L, H < L → L ∈ 𝔉) → 𝔉₀ ⊆ 𝔉 → P 𝔉 → P (TopComb.addClass 𝔉 H)) :
    P univ := by
  suffices h : ∀ (n : ℕ) (𝔉 : Set (Subgroup G)), IsClosedFamily 𝔉 → 𝔉₀ ⊆ 𝔉 → P 𝔉 →
      (𝔉ᶜ).ncard = n → P univ from h _ 𝔉₀ h𝔉₀ le_rfl h0 rfl
  intro n
  induction n using Nat.strong_induction_on with | _ n ih =>
  intro 𝔉 h𝔉 hsub hP hn
  by_cases hu : 𝔉ᶜ = ∅
  · rwa [compl_empty_iff.1 hu] at hP
  obtain ⟨H, hH, hmax⟩ := (toFinite 𝔉ᶜ).exists_maximal (nonempty_iff_ne_empty.2 hu)
  have hH' : ∀ L, H < L → L ∈ 𝔉 := fun L hL ↦ by
    by_contra h
    exact hL.not_ge (hmax h hL.le)
  refine ih _ ?_ (TopComb.addClass 𝔉 H) (h𝔉.addClass hH') (hsub.trans subset_union_left)
    (step 𝔉 H h𝔉 hH hH' hsub hP) rfl
  rw [← hn]
  refine ncard_lt_ncard ⟨compl_subset_compl.2 subset_union_left, fun h ↦ ?_⟩
  exact h hH (mem_addClass_self 𝔉 H)

variable (H) in
/-- The closed family of the subgroups larger than a conjugate of `H`. -/
def aboveFamily : Set (Subgroup G) := {L | ∃ g : G, mapConjSubgroup g H < L}

theorem isClosedFamily_aboveFamily : IsClosedFamily (aboveFamily H) where
  conj := by
    rintro L ⟨g', h⟩ g
    exact ⟨g * g', by
      rw [mapConjSubgroup_mul]
      exact mapConjSubgroup_lt g h⟩
  mono := by
    rintro L ⟨g, h⟩ L' hL
    exact ⟨g, h.trans_le hL⟩

theorem mem_aboveFamily_of_lt {L : Subgroup G} (h : H < L) : L ∈ aboveFamily H :=
  ⟨1, by rwa [mapConjSubgroup_one]⟩

theorem notMem_aboveFamily [Finite G] : H ∉ aboveFamily H := by
  rintro ⟨g, h⟩
  have h1 : (mapConjSubgroup g H : Set G).ncard < (H : Set G).ncard :=
    ncard_lt_ncard h (toFinite _)
  have h2 := ncard_image_of_injective (H : Set G) (MulAut.conj g).injective
  exact (h2.symm.trans_lt h1).false

end Families

section Glue

variable [Finite G] [TopologicalSpace X] [TopologicalSpace Y]
  [ContinuousConstSMul G X] [ContinuousConstSMul G Y] {T : Type} [TopologicalSpace T]
  {𝔉 : Set (Subgroup G)} {H : Subgroup G}

/-- **Gluing over one orbit type** (tom Dieck I(7.4)). Let `φ` be a `G`-map on `X(𝔉)` and `ψ` a
`WH`-map on `X^H` which agree on `X(𝔉)^H`, both with a parameter in `T`. They have a common
extension to a `G`-map on `X(𝔉 ∪ (H))`. -/
theorem exists_glue_fixedPoints (h𝔉 : IsClosedFamily 𝔉) (hH' : ∀ L, H < L → L ∈ 𝔉)
    (hA : IsClosed (isotropyIn (X := X) 𝔉)) (hF : IsClosed (MulAction.fixedPoints H X))
    (φ : T × X → Y) (hφ : ContinuousOn φ (univ ×ˢ isotropyIn 𝔉))
    (hφG : ∀ (g : G) t, ∀ x ∈ isotropyIn (X := X) 𝔉, φ (t, g • x) = g • φ (t, x))
    (ψ : C(T × MulAction.fixedPoints H X, MulAction.fixedPoints H Y))
    (hψ : ∀ (w : NormalizerQuotient H) t x, ψ (t, w • x) = w • ψ (t, x))
    (hφψ : ∀ t (x : MulAction.fixedPoints H X), (x : X) ∈ isotropyIn (X := X) 𝔉 →
      φ (t, x) = ψ (t, x)) :
    ∃ F : T × X → Y, ContinuousOn F (univ ×ˢ isotropyIn (addClass 𝔉 H)) ∧
      (∀ (g : G) t, ∀ x ∈ isotropyIn (X := X) (addClass 𝔉 H), F (t, g • x) = g • F (t, x)) ∧
      (∀ t, ∀ x ∈ isotropyIn (X := X) 𝔉, F (t, x) = φ (t, x)) ∧
      ∀ t (x : MulAction.fixedPoints H X), F (t, x) = ψ (t, x) := by
  classical
  let F : T × X → Y := fun p ↦
    if p.2 ∈ isotropyIn (X := X) 𝔉 then φ p
    else if h : ∃ g : G, g⁻¹ • p.2 ∈ MulAction.fixedPoints H X then
      h.choose • (ψ (p.1, ⟨_, h.choose_spec⟩) : Y)
    else φ p
  have hF1 : ∀ t, ∀ x ∈ isotropyIn (X := X) 𝔉, F (t, x) = φ (t, x) := fun t x hx ↦ ite_eq_left hx
  have hF2 : ∀ (g : G) t (y : MulAction.fixedPoints H X),
      F (t, g • (y : X)) = g • (ψ (t, y) : Y) := by
    intro g t y
    by_cases hy : (y : X) ∈ isotropyIn (X := X) 𝔉
    · rw [hF1 _ _ ((mem_isotropyIn_smul_iff h𝔉 g _).2 hy), hφG g t _ hy, hφψ t y hy]
    · have h1 : g • (y : X) ∉ isotropyIn (X := X) 𝔉 :=
        fun h ↦ hy ((mem_isotropyIn_smul_iff h𝔉 g _).1 h)
      have h2 : ∃ g' : G, g'⁻¹ • g • (y : X) ∈ MulAction.fixedPoints H X :=
        ⟨g, by rw [inv_smul_smul]; exact y.2⟩
      have h3 : F (t, g • (y : X)) = h2.choose • (ψ (t, ⟨_, h2.choose_spec⟩) : Y) :=
        (ite_eq_right h1).trans (dite_eq_left h2)
      rw [h3]
      suffices h : ∀ (g' : G) (h4 : g'⁻¹ • g • (y : X) ∈ MulAction.fixedPoints H X),
          g' • (ψ (t, ⟨_, h4⟩) : Y) = g • (ψ (t, y) : Y) from h _ h2.choose_spec
      intro g' h4
      let n : G := g'⁻¹ * g
      have hz : g'⁻¹ • g • (y : X) ∉ isotropyIn (X := X) 𝔉 :=
        fun h ↦ h1 ((mem_isotropyIn_smul_iff h𝔉 _ _).1 h)
      have e1 := stabilizer_eq_of_notMem hH' y.2 hy
      have e2 := stabilizer_eq_of_notMem hH' h4 hz
      have hn : mapConjSubgroup n H = H := by
        rw [smul_smul, MulAction.stabilizer_smul_eq_stabilizer_map_conj, e1] at e2
        exact e2
      have hn' : n ∈ Subgroup.normalizer (H : Set G) := by
        rw [Subgroup.mem_normalizer_iff]
        intro h
        constructor
        · intro hh
          have h5 : n * h * n⁻¹ ∈ mapConjSubgroup n H := ⟨h, hh, rfl⟩
          rwa [hn] at h5
        · intro hh
          have h5 : n * h * n⁻¹ ∈ mapConjSubgroup n H := by
            rw [hn]
            exact hh
          obtain ⟨h', hh', h6⟩ := h5
          have h7 : h' = h := (MulAut.conj n).injective h6
          rwa [← h7]
      have h5 := congrArg Subtype.val
        (hψ ((⟨n, hn'⟩ : Subgroup.normalizer (H : Set G)) : NormalizerQuotient H) t y)
      have h6 : (((⟨n, hn'⟩ : Subgroup.normalizer (H : Set G)) : NormalizerQuotient H) • y) =
          (⟨_, h4⟩ : MulAction.fixedPoints H X) := Subtype.ext (mul_smul _ _ _)
      rw [h6] at h5
      rw [h5]
      change g' • (g'⁻¹ * g) • (ψ (t, y) : Y) = _
      rw [mul_smul, smul_inv_smul]
  have hF3 : ∀ t (x : MulAction.fixedPoints H X), F (t, x) = ψ (t, x) := fun t x ↦ by
    have := hF2 1 t x
    rwa [one_smul, one_smul] at this
  refine ⟨F, ?_, ?_, hF1, hF3⟩
  · let S : Option G → Set (T × X) := fun o ↦ o.elim (univ ×ˢ isotropyIn (X := X) 𝔉)
      fun g ↦ {p | g⁻¹ • p.2 ∈ MulAction.fixedPoints H X}
    have hS : (univ ×ˢ isotropyIn (X := X) (addClass 𝔉 H) : Set (T × X)) = ⋃ o, S o := by
      ext p
      rw [mem_iUnion, Option.exists]
      exact (and_iff_right (mem_univ _)).trans ((mem_isotropyIn_addClass_iff h𝔉 hH' p.2).trans
        (or_congr (and_iff_right (mem_univ _)).symm Iff.rfl))
    rw [hS]
    refine (locallyFinite_of_finite S).continuousOn_iUnion ?_ ?_
    · rintro (_ | g)
      · exact isClosed_univ.prod hA
      · exact hF.preimage ((continuous_const_smul g⁻¹).comp continuous_snd)
    · rintro (_ | g)
      · exact hφ.congr fun p hp ↦ hF1 p.1 p.2 hp.2
      · rw [continuousOn_iff_continuous_domRestrict]
        have h1 : Continuous fun p : S (some g) ↦
            g • (ψ (p.1.1, ⟨g⁻¹ • p.1.2, p.2⟩) : Y) := by
          refine (continuous_const_smul g).comp (continuous_subtype_val.comp (ψ.continuous.comp ?_))
          exact (continuous_fst.comp continuous_subtype_val).prodMk
            (((continuous_const_smul g⁻¹).comp
              (continuous_snd.comp continuous_subtype_val)).subtype_mk _)
        refine h1.congr fun p ↦ ?_
        have h2 := hF2 g p.1.1 ⟨g⁻¹ • p.1.2, p.2⟩
        rw [smul_inv_smul] at h2
        exact h2.symm
  · intro g t x hx
    rcases (mem_isotropyIn_addClass_iff h𝔉 hH' x).1 hx with h | ⟨g', h⟩
    · rw [hF1 _ _ h, hF1 _ _ ((mem_isotropyIn_smul_iff h𝔉 g _).2 h), hφG g t x h]
    · have h1 := hF2 g' t ⟨_, h⟩
      have h2 := hF2 (g * g') t ⟨_, h⟩
      rw [mul_smul, smul_inv_smul] at h2
      rw [smul_inv_smul] at h1
      rw [h2, h1, mul_smul]

end Glue

end TopComb
