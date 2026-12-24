module

public import TopComb.EquivariantHomotopy.AdmissibleStable.LimitsOver
public import TopComb.EquivariantHomotopy.IndexedSpectra.Spectrum

/-!
# Spectra indexed by a class of representations

Let `𝒜` be a class of complex representations of a group `G` (`TopComb.AdmissibleReps`), for example
the class of the continuous representations of a compact Lie group.

* `TopComb.IndexedSpectrumOver 𝒜`: the notion of spectrum of T. tom Dieck, *Transformation Groups*,
  de Gruyter, 1987, (6.2), p. 141, with one space `E(V)` for each representation `V` in the class
  `𝒜`. This also covers the restricted spectra of Remark (i) on p. 143.
* `TopComb.IndexedSpectrumOver.extend`: such a spectrum extends to a spectrum indexed by all complex
  representations, with one-point spaces `E(V)` for the representations `V` which do not belong to
  `𝒜`. This is possible since `𝒜` is closed under subrepresentations.
* `TopComb.IndexedSpectrum.over 𝒜`: the restriction of a spectrum indexed by all complex
  representations to the class `𝒜`.

The extension is used only to apply the constructions for spectra indexed by all representations.
The groups of a spectrum over `𝒜` are formed over the representations in `𝒜`, where the extension
has the given spaces and structure maps.
-/

@[expose] public section

noncomputable section

open Set Topology

universe v u u₁

namespace TopComb

open ComplexRep AdmissibleReps PointedGSpace

variable {G : Type v} [Group G]

/-! ### The space `X` if a proposition holds, and a point otherwise -/

namespace PointedGSpace

variable {p : Prop} {X : p → PointedGSpace.{u} G} {Z : PointedGSpace.{u₁} G}

/-- For a proposition `p` and pointed `G`-spaces `X_h`, `h` a proof of `p`, the product of the
spaces `X_h`: it is `X_h` if `p` holds, and a point otherwise. -/
def guarded (p : Prop) (X : p → PointedGSpace.{u} G) : PointedGSpace.{u} G :=
  ⟨∀ h : PLift p, X h.down, fun h ↦ (X h.down).pt, fun g ↦ funext fun h ↦ (X h.down).smul_pt g⟩

/-- The map `guarded p X → X_h` for a proof `h` of `p`. It is a homeomorphism with the inverse
`TopComb.PointedGSpace.toGuarded`. -/
def ofGuarded (h : p) :
    PointedEquivariantMap G (guarded p X) (X h) (guarded p X).pt (X h).pt :=
  ⟨⟨⟨fun x : ∀ h : PLift p, X h.down ↦ x ⟨h⟩, continuous_apply (⟨h⟩ : PLift p)⟩, fun _ _ ↦ rfl⟩,
    rfl⟩

/-- The map `Z → guarded p X` of a family of maps `Z → X_h`. -/
def guardedLift (f : ∀ h : p, PointedEquivariantMap G Z (X h) Z.pt (X h).pt) :
    PointedEquivariantMap G Z (guarded p X) Z.pt (guarded p X).pt :=
  ⟨⟨⟨fun z (h : PLift p) ↦ (f h.down).1 z, continuous_pi fun h ↦ (f h.down).1.continuous⟩,
    fun g z ↦ funext fun h ↦ (f h.down).1.map_smul g z⟩, funext fun h ↦ (f h.down).2⟩

/-- The map `X_h → guarded p X` for a proof `h` of `p`. -/
def toGuarded (h : p) :
    PointedEquivariantMap G (X h) (guarded p X) (X h).pt (guarded p X).pt :=
  guardedLift fun _ ↦ .id G (X h).pt

theorem ofGuarded_comp_guardedLift (f : ∀ h : p, PointedEquivariantMap G Z (X h) Z.pt (X h).pt)
    (h : p) : (ofGuarded h).comp (guardedLift f) = f h := rfl

theorem ofGuarded_comp_toGuarded (h : p) :
    (ofGuarded h).comp (toGuarded (X := X) h) = .id G (X h).pt := rfl

theorem toGuarded_comp_ofGuarded (h : p) :
    (toGuarded h).comp (ofGuarded (X := X) h) = .id G (guarded p X).pt := rfl

/-- Two maps to `guarded p X` are homotopic if their composites with the maps `guarded p X → X_h`
are homotopic. -/
theorem guarded_homotopic {f f' : PointedEquivariantMap G Z (guarded p X) Z.pt (guarded p X).pt}
    (H : ∀ h : p, PointedEquivariantHomotopic ((ofGuarded h).comp f) ((ofGuarded h).comp f')) :
    PointedEquivariantHomotopic f f' := by
  choose K hK using H
  exact ⟨{
    toFun := fun q (h : PLift p) ↦ K h.down q
    continuous_toFun := continuous_pi fun h ↦ (K h.down).continuous
    map_zero_left := fun z ↦ funext fun h ↦ (K h.down).map_zero_left z
    map_one_left := fun z ↦ funext fun h ↦ (K h.down).map_one_left z
    prop' := fun t g z ↦ funext fun h ↦ (K h.down).prop' t g z },
    fun t ↦ funext fun h ↦ hK h.down t⟩

end PointedGSpace

/-! ### Spectra over a class of representations -/

/-- **A spectrum over a class of representations** (T. tom Dieck, *Transformation Groups*, (6.2),
p. 141, and Remark (i), p. 143). For a compact Lie group `𝒜` is the class of the continuous complex
representations. The structure maps `φ_{W,V} : S^U ∧ E(V) → E(W)` are given for `V, W ∈ 𝒜` and each
`U` with `U ⊕ V ≅ W`; they depend only on the existence of an isomorphism. -/
structure IndexedSpectrumOver (𝒜 : AdmissibleReps G) where
  /-- The pointed `G`-spaces `E(V)`, `V ∈ 𝒜`. -/
  space : ∀ V : ComplexRep G, V ∈ 𝒜 → PointedGSpace.{u} G
  /-- The structure maps `φ_{W,V} : S^U ∧ E(V) → E(W)`. -/
  str : ∀ {U V W : ComplexRep G} (hV : V ∈ 𝒜) (hW : W ∈ 𝒜), Nonempty ((U.prod V).Iso W) →
    PointedEquivariantMap G (susp U (space V hV)) (space W hW) (susp U (space V hV)).pt
      (space W hW).pt
  /-- The homotopy equivalences `h(W, V) : E(V) → E(W)`. -/
  h : ∀ {V W : ComplexRep G} (hV : V ∈ 𝒜) (hW : W ∈ 𝒜), Nonempty (V.Iso W) →
    PointedEquivariantMap G (space V hV) (space W hW) (space V hV).pt (space W hW).pt
  h_equiv : ∀ {V W : ComplexRep G} (hV : V ∈ 𝒜) (hW : W ∈ 𝒜) (e : Nonempty (V.Iso W)),
    ∃ k : PointedEquivariantMap G (space W hW) (space V hV) (space W hW).pt (space V hV).pt,
      PointedEquivariantHomotopic (k.comp (h hV hW e)) (.id G _) ∧
        PointedEquivariantHomotopic ((h hV hW e).comp k) (.id G _)
  h_comp : ∀ {V₁ V₂ V₃ : ComplexRep G} (h₁ : V₁ ∈ 𝒜) (h₂ : V₂ ∈ 𝒜) (h₃ : V₃ ∈ 𝒜)
    (e : Nonempty (V₁.Iso V₂)) (e' : Nonempty (V₂.Iso V₃)) (e'' : Nonempty (V₁.Iso V₃)),
    (h h₂ h₃ e').comp (h h₁ h₂ e) = h h₁ h₃ e''
  str_h : ∀ {U U' V₁ V₂ W₁ W₂ : ComplexRep G} (hV₁ : V₁ ∈ 𝒜) (hV₂ : V₂ ∈ 𝒜) (hW₁ : W₁ ∈ 𝒜)
    (hW₂ : W₂ ∈ 𝒜) (k : U.Iso U') (e : Nonempty (V₁.Iso V₂)) (e' : Nonempty (W₁.Iso W₂))
    (e₁ : Nonempty ((U.prod V₁).Iso W₁)) (e₂ : Nonempty ((U'.prod V₂).Iso W₂)),
    PointedEquivariantHomotopic ((h hW₁ hW₂ e').comp (str hV₁ hW₁ e₁))
      ((str hV₂ hW₂ e₂).comp ((mapLeft (space V₂ hV₂) (repSphereMap k.real k.map_smul)).comp
        (mapRight (repSphere G U) (h hV₁ hV₂ e))))
  str_str : ∀ (U V W : ComplexRep G) (hW : W ∈ 𝒜) (hVW : V.prod W ∈ 𝒜)
    (hUVW : U.prod (V.prod W) ∈ 𝒜), PointedEquivariantHomotopic
    ((str (U := U) (V := V.prod W) hVW hUVW ⟨.refl _⟩).comp
      (mapRight (repSphere G U) (str (U := V) (V := W) hW hVW ⟨.refl _⟩)))
    ((str (U := U.prod V) (V := W) hW hUVW ⟨.assoc U V W⟩).comp
      (sumMap (U := U) (V := V) (Iso.refl (U.prod V)).real (Iso.refl (U.prod V)).map_smul
        (space W hW)))

variable {𝒜 ℬ : AdmissibleReps G}

namespace IndexedSpectrum

/-- **The restriction of a spectrum to a class of representations.** -/
def over (E : IndexedSpectrum.{v, u} G) (𝒜 : AdmissibleReps G) :
    IndexedSpectrumOver.{v, u} 𝒜 where
  space V _ := E.space V
  str _ _ e := E.str e
  h _ _ e := E.h e
  h_equiv _ _ e := E.h_equiv e
  h_comp _ _ _ e e' e'' := E.h_comp e e' e''
  str_h _ _ _ _ k e e' e₁ e₂ := E.str_h k e e' e₁ e₂
  str_str U V W _ _ _ := E.str_str U V W

end IndexedSpectrum

namespace IndexedSpectrumOver

variable (E : IndexedSpectrumOver.{v, u} 𝒜)

/-- The restriction of a spectrum over `ℬ` to a smaller class `𝒜`. -/
def restrict (E : IndexedSpectrumOver.{v, u} ℬ) (h : 𝒜 ≤ ℬ) : IndexedSpectrumOver.{v, u} 𝒜 where
  space V hV := E.space V (h hV)
  str hV hW e := E.str (h hV) (h hW) e
  h hV hW e := E.h (h hV) (h hW) e
  h_equiv hV hW e := E.h_equiv (h hV) (h hW) e
  h_comp h₁ h₂ h₃ e e' e'' := E.h_comp (h h₁) (h h₂) (h h₃) e e' e''
  str_h h₁ h₂ h₃ h₄ k e e' e₁ e₂ := E.str_h (h h₁) (h h₂) (h h₃) (h h₄) k e e' e₁ e₂
  str_str U V W h₁ h₂ h₃ := E.str_str U V W (h h₁) (h h₂) (h h₃)

/-- **The extension of a spectrum over `𝒜`** to a spectrum indexed by all complex representations:
for `V ∉ 𝒜` the space `E(V)` is a point. -/
def extend : IndexedSpectrum.{v, u} G where
  space V := guarded (V ∈ 𝒜) (E.space V)
  str {U _ _} e := guardedLift fun hW ↦ (E.str (right_mem e.some hW) hW e).comp
    (mapRight (repSphere G U) (ofGuarded (right_mem e.some hW)))
  h e := guardedLift fun hW ↦ (E.h (mem_of_iso e.some.symm hW) hW e).comp
    (ofGuarded (mem_of_iso e.some.symm hW))
  h_equiv {V W} e := by
    refine ⟨guardedLift fun hV ↦ (E.h_equiv hV (mem_of_iso e.some hV) e).choose.comp
      (ofGuarded (mem_of_iso e.some hV)), guarded_homotopic fun hV ↦ ?_,
        guarded_homotopic fun hW ↦ ?_⟩
    · exact (E.h_equiv hV (mem_of_iso e.some hV) e).choose_spec.1.comp (.refl (ofGuarded hV))
    · exact (E.h_equiv (mem_of_iso e.some.symm hW) hW e).choose_spec.2.comp (.refl (ofGuarded hW))
  h_comp {V₁ V₂ V₃} e e' e'' := Subtype.ext (EquivariantMap.ext fun x ↦ funext fun h₃ ↦ by
    have h₂ := mem_of_iso e'.some.symm h₃.down
    have h₁ := mem_of_iso e.some.symm h₂
    exact congrArg (fun f : PointedEquivariantMap G (E.space V₁ h₁) (E.space V₃ h₃.down) _ _ ↦
      f.1 (x ⟨h₁⟩)) (E.h_comp h₁ h₂ h₃.down e e' e''))
  str_h {U U' V₁ V₂ W₁ W₂} k e e' e₁ e₂ := guarded_homotopic fun hW₂ ↦ by
    have hW₁ := mem_of_iso e'.some.symm hW₂
    have hV₁ := right_mem e₁.some hW₁
    have hV₂ := right_mem e₂.some hW₂
    have h := (E.str_h hV₁ hV₂ hW₁ hW₂ k e e' e₁ e₂).comp
      (.refl (mapRight (repSphere G U) (ofGuarded (X := E.space V₁) hV₁)))
    refine Eq.mp (congrArg₂ PointedEquivariantHomotopic ?_ ?_) h
    · exact hom_ext fun _ _ ↦ rfl
    · exact hom_ext fun _ _ ↦ rfl
  str_str U V W := guarded_homotopic fun hUVW ↦ by
    have hVW : V.prod W ∈ 𝒜 := right_mem (.refl _) hUVW
    have hW : W ∈ 𝒜 := right_mem (.refl _) hVW
    have h := (E.str_str U V W hW hVW hUVW).comp (.refl (mapRight (repSphere G U)
      (mapRight (repSphere G V) (ofGuarded (X := E.space W) hW))))
    refine Eq.mp (congrArg₂ PointedEquivariantHomotopic ?_ ?_) h
    · exact hom_ext₂ fun _ _ _ ↦ rfl
    · refine hom_ext₂ fun u v x ↦ ?_
      refine (congrArg (E.str (U := U.prod V) hW hUVW ⟨.assoc U V W⟩).1
        (sumMap_smk (U := U) (V := V) (Iso.refl (U.prod V)).real (Iso.refl (U.prod V)).map_smul
          (E.space W hW) u v (x ⟨hW⟩))).trans ?_
      exact (congrArg (fun z ↦ (E.str (U := U.prod V) hW hUVW ⟨.assoc U V W⟩).1
        ((mapRight (repSphere G (U.prod V)) (ofGuarded (X := E.space W) hW)).1 z))
          (sumMap_smk (U := U) (V := V) (Iso.refl (U.prod V)).real (Iso.refl (U.prod V)).map_smul
            (guarded (W ∈ 𝒜) (E.space W)) u v x)).symm

end IndexedSpectrumOver

end TopComb
