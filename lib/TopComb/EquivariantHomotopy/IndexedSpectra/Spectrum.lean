module

public import TopComb.EquivariantHomotopy.IndexedSpectra.Exchange
public import TopComb.EquivariantHomotopy.IndexedSpectra.StableSystem

/-!
# Spectra indexed by the complex representations of a group

* `TopComb.IndexedSpectrum G`: the notion of spectrum of T. tom Dieck, *Transformation Groups*,
  de Gruyter, 1987, (6.2), p. 141. It consists of pointed `G`-spaces `E(V)`, one for each complex
  representation `V`, maps `S^U ∧ E(V) → E(W)` for `U ⊕ V ≅ W`, and homotopy equivalences
  `E(V) → E(W)` for `V ≅ W`.
* `TopComb.HomotopySpectrum G`: the corresponding structure in the homotopy category. Each
  spectrum has an underlying homotopy spectrum (`TopComb.IndexedSpectrum.toHomotopySpectrum`), and
  the smash product `E ∧ Y` with a pointed `G`-space is a homotopy spectrum
  (`TopComb.HomotopySpectrum.smash`).
* `TopComb.HomotopySpectrum.system`: the direct system of the homotopy sets `[S^V ∧ X, B(V)]⁰_G`
  with the maps `b_{W,V}` of p. 141–142; it is a system with additive structure.
* `TopComb.SpectrumClasses X B`: the direct limit of this system. For `B = E ∧ Y` it is the abelian
  group `χ₀ᴳ(X; Y)` of the spectrum `χ = E` (p. 142).
-/

@[expose] public section

noncomputable section

open Set Topology OnePoint

universe v u u₁ u₂ u₃ u₄

namespace TopComb

open ComplexRep PointedGSpace

open scoped PointedGSpace.HoMap

open PointedGSpace.HoMap

/-! ### Spectra -/

/-- **A spectrum** (T. tom Dieck, *Transformation Groups*, (6.2), p. 141). The structure maps
`φ_{W,V} : S^U ∧ E(V) → E(W)` are given for each `U` with `U ⊕ V ≅ W`; they depend only on the
existence of an isomorphism. -/
structure IndexedSpectrum (G : Type v) [Group G] where
  /-- The pointed `G`-spaces `E(V)`. -/
  space : ComplexRep G → PointedGSpace.{u} G
  /-- The structure maps `φ_{W,V} : S^U ∧ E(V) → E(W)`. -/
  str : ∀ {U V W : ComplexRep G}, Nonempty ((U.prod V).Iso W) →
    PointedEquivariantMap G (susp U (space V)) (space W) (susp U (space V)).pt (space W).pt
  /-- The homotopy equivalences `h(W, V) : E(V) → E(W)`. -/
  h : ∀ {V W : ComplexRep G}, Nonempty (V.Iso W) →
    PointedEquivariantMap G (space V) (space W) (space V).pt (space W).pt
  h_equiv : ∀ {V W : ComplexRep G} (e : Nonempty (V.Iso W)),
    ∃ k : PointedEquivariantMap G (space W) (space V) (space W).pt (space V).pt,
      PointedEquivariantHomotopic (k.comp (h e)) (.id G _) ∧
        PointedEquivariantHomotopic ((h e).comp k) (.id G _)
  h_comp : ∀ {V₁ V₂ V₃ : ComplexRep G} (e : Nonempty (V₁.Iso V₂)) (e' : Nonempty (V₂.Iso V₃))
    (e'' : Nonempty (V₁.Iso V₃)), (h e').comp (h e) = h e''
  str_h : ∀ {U U' V₁ V₂ W₁ W₂ : ComplexRep G} (k : U.Iso U') (e : Nonempty (V₁.Iso V₂))
    (e' : Nonempty (W₁.Iso W₂)) (e₁ : Nonempty ((U.prod V₁).Iso W₁))
    (e₂ : Nonempty ((U'.prod V₂).Iso W₂)), PointedEquivariantHomotopic ((h e').comp (str e₁))
      ((str e₂).comp ((mapLeft (space V₂) (repSphereMap k.real k.map_smul)).comp
        (mapRight (repSphere G U) (h e))))
  str_str : ∀ U V W : ComplexRep G, PointedEquivariantHomotopic
    ((str (U := U) (V := V.prod W) ⟨.refl _⟩).comp
      (mapRight (repSphere G U) (str (U := V) (V := W) ⟨.refl _⟩)))
    ((str (U := U.prod V) (V := W) ⟨.assoc U V W⟩).comp
      (sumMap (U := U) (V := V) (Iso.refl (U.prod V)).real (Iso.refl (U.prod V)).map_smul
        (space W)))

/-- **A spectrum in the homotopy category**: pointed `G`-spaces `B(V)` and pointed homotopy classes
of maps `S^U ∧ B(V) → B(W)` for the isomorphisms `U ⊕ V ≅ W`, which are independent of the
isomorphism and associative. -/
structure HomotopySpectrum (G : Type v) [Group G] where
  /-- The pointed `G`-spaces `B(V)`. -/
  space : ComplexRep G → PointedGSpace.{u} G
  /-- The classes of the structure maps. -/
  str : ∀ {U V W : ComplexRep G}, (U.prod V).Iso W → HoMap (susp U (space V)) (space W)
  str_iso : ∀ {U U' V W : ComplexRep G} (k : U.Iso U') (e : (U.prod V).Iso W)
    (e' : (U'.prod V).Iso W), str e' ⊚ hoLeft (space V) (isoHo k) = str e
  str_str : ∀ {U U' V W W' : ComplexRep G} (ψ : (U'.prod W).Iso W') (φ : (U.prod V).Iso W),
    str ψ ⊚ hoRight (repSphere G U') (str φ) =
      str (ψ.sum φ) ⊚ joinHo (.refl (U'.prod U)) (space V)

variable {G : Type v} [Group G]

namespace IndexedSpectrum

variable (E : IndexedSpectrum.{v, u} G)

/-- The map `h(V, V)` is homotopic to the identity. -/
theorem of_h_self {V : ComplexRep G} (e : Nonempty (V.Iso V)) : of (E.h e) = HoMap.id _ := by
  obtain ⟨k, hk, -⟩ := E.h_equiv e
  have h1 : of k ⊚ of (E.h e) = HoMap.id _ := Quotient.sound hk
  have h2 : of (E.h e) ⊚ of (E.h e) = of (E.h e) := congrArg of (E.h_comp e e e)
  rw [← id_comp (of (E.h e)), ← h1, comp_assoc, h2]

/-- The structure maps for two representations `W ≅ W'` differ by the map `h(W', W)`. -/
theorem of_h_comp_of_str {U V W W' : ComplexRep G} (e : Nonempty ((U.prod V).Iso W))
    (e' : Nonempty ((U.prod V).Iso W')) (k : Nonempty (W.Iso W')) :
    of (E.h k) ⊚ of (E.str e) = of (E.str e') := by
  have h1 := of_eq_of_homotopic (E.str_h (.refl U) ⟨.refl V⟩ k e e')
  have h2 : of (repSphereMap (Iso.refl U).real (Iso.refl U).map_smul) =
      HoMap.id (repSphere G U) :=
    congrArg of (Subtype.ext (EquivariantMap.ext fun u ↦ by
      induction u using OnePoint.rec with
      | infty => rfl
      | coe u => rfl))
  refine Eq.trans h1 ?_
  change of (E.str e') ⊚ hoLeft (E.space V) (of (repSphereMap (Iso.refl U).real _)) ⊚
    hoRight (repSphere G U) (of (E.h _)) = _
  rw [h2, hoLeft_id, of_h_self, hoRight_id, id_comp, comp_id]

/-- **The homotopy spectrum of a spectrum.** -/
def toHomotopySpectrum : HomotopySpectrum.{v, u} G where
  space := E.space
  str e := of (E.str ⟨e⟩)
  str_iso {U U' V W} k e e' := by
    have h1 := of_eq_of_homotopic (E.str_h k ⟨.refl V⟩ ⟨.refl W⟩ ⟨e⟩ ⟨e'⟩)
    have h2 : of (E.h ⟨.refl W⟩) ⊚ of (E.str ⟨e⟩) = of (E.str ⟨e'⟩) ⊚
      hoLeft (E.space V) (isoHo k) ⊚ hoRight (repSphere G U) (of (E.h ⟨.refl V⟩)) := h1
    rw [of_h_self, of_h_self, hoRight_id, id_comp, comp_id] at h2
    exact h2.symm
  str_str {U U' V W W'} ψ φ := by
    have h1 : of (E.str (U := U') (V := U.prod V) ⟨.refl _⟩) ⊚
        hoRight (repSphere G U') (of (E.str (U := U) (V := V) ⟨.refl _⟩)) =
          of (E.str (U := U'.prod U) (V := V) ⟨.assoc U' U V⟩) ⊚
            joinHo (.refl (U'.prod U)) (E.space V) := Quotient.sound (E.str_str U' U V)
    have h2 : of (E.str ⟨ψ⟩) ⊚ hoRight (repSphere G U') (of (E.h ⟨φ⟩)) =
        of (E.h ⟨((Iso.refl U').prod φ).trans ψ⟩) ⊚
          of (E.str (U := U') (V := U.prod V) ⟨.refl _⟩) := by
      have h3 := of_eq_of_homotopic (E.str_h (.refl U') ⟨φ⟩ ⟨((Iso.refl U').prod φ).trans ψ⟩
        ⟨.refl _⟩ ⟨ψ⟩)
      refine Eq.trans ?_ h3.symm
      change _ = of (E.str ⟨ψ⟩) ⊚ hoLeft (E.space W) (of (repSphereMap (Iso.refl U').real _)) ⊚
        hoRight (repSphere G U') (of (E.h _))
      have h4 : of (repSphereMap (Iso.refl U').real (Iso.refl U').map_smul) =
          HoMap.id (repSphere G U') :=
        congrArg of (Subtype.ext (EquivariantMap.ext fun u ↦ by
          induction u using OnePoint.rec with
          | infty => rfl
          | coe u => rfl))
      rw [h4, hoLeft_id, id_comp]
    rw [← E.of_h_comp_of_str ⟨.refl _⟩ ⟨φ⟩ ⟨φ⟩, hoRight_comp, ← comp_assoc, h2, comp_assoc, h1,
      ← comp_assoc, E.of_h_comp_of_str]

end IndexedSpectrum

namespace HomotopySpectrum

/-! ### Smash products -/

theorem str_eq (B : HomotopySpectrum.{v, u} G) {U V W : ComplexRep G} (e e' : (U.prod V).Iso W) :
    B.str e = B.str e' := by
  rw [← B.str_iso (.refl U) e e, B.str_iso (.refl U) e' e]

/-- **The smash product** `B ∧ Y` of a homotopy spectrum and a pointed `G`-space, with the spaces
`B(V) ∧ Y`. -/
def smash (B : HomotopySpectrum.{v, u} G) (Y : PointedGSpace.{u₁} G) :
    HomotopySpectrum.{v, max u u₁} G where
  space V := (B.space V).smash Y
  str {U V _} e := hoLeft Y (B.str e) ⊚ assocHo (repSphere G U) (B.space V) Y
  str_iso {U U' V W} k e e' := by
    rw [comp_assoc, assocHo_hoLeft, ← comp_assoc, ← hoLeft_comp, B.str_iso k e e']
  str_str {U U' V W W'} ψ φ := by
    rw [hoRight_comp, comp_assoc, ← comp_assoc (assocHo _ _ _), assocHo_hoRight_hoLeft, comp_assoc,
      ← comp_assoc (hoLeft Y (B.str ψ)), ← hoLeft_comp, B.str_str, hoLeft_comp, comp_assoc,
      comp_assoc, assocHo_joinHo]

/-- **A morphism of homotopy spectra**: classes `B(V) → B'(V)` which are compatible with the
structure maps. -/
structure Hom (B : HomotopySpectrum.{v, u} G) (B' : HomotopySpectrum.{v, u₁} G) where
  /-- The classes `B(V) → B'(V)`. -/
  app : ∀ V, HoMap (B.space V) (B'.space V)
  comm : ∀ {U V W : ComplexRep G} (e : (U.prod V).Iso W),
    app W ⊚ B.str e = B'.str e ⊚ hoRight (repSphere G U) (app V)

/-- The morphism `B ∧ Y → B ∧ Y'` of a pointed homotopy class `Y → Y'`. -/
def smashHom (B : HomotopySpectrum.{v, u} G) {Y : PointedGSpace.{u₁} G} {Y' : PointedGSpace.{u₂} G}
    (β : HoMap Y Y') : Hom (B.smash Y) (B.smash Y') where
  app V := hoRight (B.space V) β
  comm {U V W} e := by
    change hoRight (B.space W) β ⊚ hoLeft Y (B.str e) ⊚ assocHo _ _ _ =
      (hoLeft Y' (B.str e) ⊚ assocHo _ _ _) ⊚ hoRight _ (hoRight (B.space V) β)
    rw [comp_assoc, assocHo_hoRight_hoRight, ← comp_assoc, ← hoLeft_hoRight, comp_assoc]

end HomotopySpectrum

/-! ### The abelian groups of homotopy classes -/

namespace PointedGSpace

variable {V W U : ComplexRep G} {X : PointedGSpace.{u₁} G} {X' : PointedGSpace.{u₄} G}
  {B : PointedGSpace.{u₂} G}
  {B' : PointedGSpace.{u₃} G}

/-- **The abelian group** `[S^{ℂ ⊕ V} ∧ X, B]⁰_G` (T. tom Dieck, *Transformation Groups*,
p. 140). -/
instance instAddCommGroupHoMap (V : ComplexRep G) (X : PointedGSpace.{u₁} G)
    (B : PointedGSpace.{u₂} G) : AddCommGroup (HoMap (susp ((line G).prod V) X) B) :=
  repAddCommGroup (lineSplit G V) (lineSplit_smul G V) X.smul_pt B.smul_pt

theorem hoMap_add_def (c d : HoMap (susp ((line G).prod V) X) B) :
    c + d = pinchAddClasses (complexPinch G V) OnePoint.isClosed_infty B.smul_pt c d := rfl

theorem hoMap_zero_def : (0 : HoMap (susp ((line G).prod V) X) B) = zero _ _ := rfl

/-- Composition with a class `B → B'` is a homomorphism. -/
theorem comp_add (k : HoMap B B') (c d : HoMap (susp ((line G).prod V) X) B) :
    k ⊚ (c + d) = k ⊚ c + k ⊚ d := by
  induction c using Quotient.inductionOn with
  | h f =>
  induction d using Quotient.inductionOn with
  | h g =>
  induction k using Quotient.inductionOn with
  | h k =>
    refine congrArg of (hom_ext (A := repSphere G ((line G).prod V)) (B := X)
      (f₀ := k.comp (pinchAdd (complexPinch G V) OnePoint.isClosed_infty B.smul_pt f g))
      (f₁ := pinchAdd (complexPinch G V) OnePoint.isClosed_infty B'.smul_pt
        (k.comp f) (k.comp g)) fun s x ↦ ?_)
    rcases (complexPinch G V).disj s with h | h
    · exact (congrArg k.1 (pinchAdd_of_left (complexPinch G V) OnePoint.isClosed_infty B.smul_pt
        f g h x)).trans (pinchAdd_of_left (complexPinch G V) OnePoint.isClosed_infty B'.smul_pt
          (k.comp f) (k.comp g) h x).symm
    · exact (congrArg k.1 (pinchAdd_of_right (complexPinch G V) OnePoint.isClosed_infty B.smul_pt
        f g h x)).trans (pinchAdd_of_right (complexPinch G V) OnePoint.isClosed_infty B'.smul_pt
          (k.comp f) (k.comp g) h x).symm

/-- Composition with the map `S^{ℂ ⊕ V} ∧ X' → S^{ℂ ⊕ V} ∧ X` of a class `X' → X` is a
homomorphism. -/
theorem add_comp_hoRight (α : HoMap X' X) (c d : HoMap (susp ((line G).prod V) X) B) :
    (c + d) ⊚ hoRight (repSphere G ((line G).prod V)) α = c ⊚ hoRight _ α + d ⊚ hoRight _ α := by
  induction c using Quotient.inductionOn with
  | h f =>
  induction d using Quotient.inductionOn with
  | h g =>
  induction α using Quotient.inductionOn with
  | h α =>
    let a := mapRight (repSphere G ((line G).prod V)) α
    refine congrArg of (hom_ext (f₀ := (pinchAdd (complexPinch G V) OnePoint.isClosed_infty
      B.smul_pt f g).comp a) (f₁ := pinchAdd (complexPinch G V) OnePoint.isClosed_infty B.smul_pt
        (f.comp a) (g.comp a)) fun s x ↦ ?_)
    rcases (complexPinch G V).disj s with h | h
    · exact (pinchAdd_of_left (complexPinch G V) OnePoint.isClosed_infty B.smul_pt f g h
        (α.1 x)).trans (pinchAdd_of_left (complexPinch G V) OnePoint.isClosed_infty B.smul_pt
          (f.comp a) (g.comp a) h x).symm
    · exact (pinchAdd_of_right (complexPinch G V) OnePoint.isClosed_infty B.smul_pt f g h
        (α.1 x)).trans (pinchAdd_of_right (complexPinch G V) OnePoint.isClosed_infty B.smul_pt
          (f.comp a) (g.comp a) h x).symm

/-- The suspension maps `[S^{ℂ ⊕ V} ∧ X, B]⁰_G → [S^{ℂ ⊕ W} ∧ X, S^U ∧ B]⁰_G` are
homomorphisms. -/
theorem stabHo_add (e : (U.prod V).Iso W) (c d : HoMap (susp ((line G).prod V) X) B) :
    stabHo e.line (c + d) = stabHo e.line c + stabHo e.line d := by
  induction c using Quotient.inductionOn with
  | h f =>
  induction d using Quotient.inductionOn with
  | h g =>
  let S : PointedEquivariantMap G (susp ((line G).prod V) X) B _ _ →
      PointedEquivariantMap G (susp ((line G).prod W) X) (susp U B) _ _ := fun k ↦
    (mapRight (repSphere G U) k).comp
      (sumInv (U := U) (V := (line G).prod V) e.line.real e.line.map_smul X)
  have hS : ∀ k u v x, (S k).1 (smk (A := repSphere G ((line G).prod W))
      (sphereAdd e.line.real (u, v)) x) =
        smk (A := repSphere G U) u (k.1 (smk (A := repSphere G ((line G).prod V)) v x)) :=
    fun k u v x ↦ by
      have h1 := sumInv_sumMap (U := U) (V := (line G).prod V) e.line.real e.line.map_smul X
        (smk (A := repSphere G U) u (smk (A := repSphere G ((line G).prod V)) v x))
      rw [sumMap_smk (U := U) (V := (line G).prod V) e.line.real e.line.map_smul X u v x] at h1
      exact congrArg (mapRight (repSphere G U) k).1 h1
  have hL : ∀ v, sphereAdd (U := U) (V := (line G).prod V) (W := (line G).prod W) e.line.real
      (∞, v) = ∞ := sphereAdd_infty_left _
  have hR : ∀ u, sphereAdd (U := U) (V := (line G).prod V) (W := (line G).prod W) e.line.real
      (u, ∞) = ∞ := sphereAdd_infty_right _
  let P : Pinch G (∞ : OnePoint ((line G).prod V)) := complexPinch G V
  let P' : Pinch G (∞ : OnePoint ((line G).prod W)) := complexPinch G W
  have hl : ∀ (u : OnePoint U) (v : OnePoint ((line G).prod V)),
      P'.left.1 (sphereAdd e.line.real (u, v)) = sphereAdd e.line.real (u, P.left.1 v) := by
    intro u v
    cases u with
    | infty => exact (congrArg P'.left.1 (hL v)).trans (P'.left.2.trans (hL _).symm)
    | coe u => cases v with
      | infty => exact (congrArg P'.left.1 (hR u)).trans (P'.left.2.trans
          ((congrArg (fun v ↦ sphereAdd e.line.real ((u : OnePoint U), v)) P.left.2).trans
            (hR u)).symm)
      | coe p =>
        refine (complexPinch_left_coe G W p.1 (e.toEquiv (u, p.2))).trans (Eq.trans ?_ (congrArg
          (fun v : OnePoint ((line G).prod V) ↦ sphereAdd e.line.real ((u : OnePoint U), v))
            (complexPinch_left_coe G V p.1 p.2)).symm)
        generalize (linePinch G).left.1 _ = r
        cases r <;> rfl
  have hr : ∀ (u : OnePoint U) (v : OnePoint ((line G).prod V)),
      P'.right.1 (sphereAdd e.line.real (u, v)) = sphereAdd e.line.real (u, P.right.1 v) := by
    intro u v
    cases u with
    | infty => exact (congrArg P'.right.1 (hL v)).trans (P'.right.2.trans (hL _).symm)
    | coe u => cases v with
      | infty => exact (congrArg P'.right.1 (hR u)).trans (P'.right.2.trans
          ((congrArg (fun v ↦ sphereAdd e.line.real ((u : OnePoint U), v)) P.right.2).trans
            (hR u)).symm)
      | coe p =>
        refine (complexPinch_right_coe G W p.1 (e.toEquiv (u, p.2))).trans (Eq.trans ?_ (congrArg
          (fun v : OnePoint ((line G).prod V) ↦ sphereAdd e.line.real ((u : OnePoint U), v))
            (complexPinch_right_coe G V p.1 p.2)).symm)
        generalize (linePinch G).right.1 _ = r
        cases r <;> rfl
  have h : S (pinchAdd P OnePoint.isClosed_infty B.smul_pt f g) =
      pinchAdd P' OnePoint.isClosed_infty (susp U B).smul_pt (S f) (S g) := by
    refine hom_ext fun w x ↦ ?_
    obtain ⟨⟨u, v⟩, rfl⟩ := (isCollapse_sphereAdd e.line.real).isQuotientMap.surjective w
    refine (hS _ u v x).trans ?_
    rcases P.disj v with h | h
    · refine Eq.trans ?_ (pinchAdd_of_left P' _ _ _ _
        ((hl u v).trans ((congrArg (fun v ↦ sphereAdd e.line.real (u, v)) h).trans (hR u))) x).symm
      rw [hr u v]
      refine Eq.trans ?_ (hS g u _ x).symm
      exact congrArg (smk (A := repSphere G U) u)
        (pinchAdd_of_left P OnePoint.isClosed_infty B.smul_pt f g h x)
    · refine Eq.trans ?_ (pinchAdd_of_right P' _ _ _ _
        ((hr u v).trans ((congrArg (fun v ↦ sphereAdd e.line.real (u, v)) h).trans (hR u))) x).symm
      rw [hl u v]
      refine Eq.trans ?_ (hS f u _ x).symm
      exact congrArg (smk (A := repSphere G U) u)
        (pinchAdd_of_right P OnePoint.isClosed_infty B.smul_pt f g h x)
  exact congrArg of h

end PointedGSpace

/-! ### The direct limits -/

namespace HomotopySpectrum

/-- **The direct system** of the homotopy sets `[S^V ∧ X, B(V)]⁰_G`. The map of an isomorphism
`U ⊕ V ≅ W` is suspension with `S^U` followed by the structure map `S^U ∧ B(V) → B(W)`
(T. tom Dieck, *Transformation Groups*, p. 141–142). -/
def system (X : PointedGSpace.{u₁} G) (B : HomotopySpectrum.{v, u} G) :
    AdditiveSystem.{v, max u₁ u} G where
  obj V := HoMap (susp V X) (B.space V)
  map e c := B.str e ⊚ stabHo e c
  map_iso k e e' c := by
    rw [← B.str_iso k e e', comp_assoc, hoLeft_isoHo_stabHo k e e']
  map_map ψ φ c := by
    rw [stabHo_comp, ← comp_assoc, B.str_str, comp_assoc, joinHo_stabHo_stabHo ψ φ (ψ.sum φ)]
  group V := instAddCommGroupHoMap V X (B.space _)
  map_add e c d := by rw [stabHo_add, comp_add]

end HomotopySpectrum

/-- **The direct limit** of the abelian groups `[S^V ∧ X, B(V)]⁰_G`. For `B = E ∧ Y` this is the
abelian group `χ₀ᴳ(X; Y)` of the spectrum `χ = E` (T. tom Dieck, *Transformation Groups*,
p. 142). -/
abbrev SpectrumClasses (X : PointedGSpace.{u₁} G) (B : HomotopySpectrum.{v, u} G) :
    Type (max v u₁ u) := (B.system X).Limit

namespace SpectrumClasses

open StableSystem HomotopySpectrum

variable {X : PointedGSpace.{u₁} G} {X' : PointedGSpace.{u₂} G} {B : HomotopySpectrum.{v, u} G}
  {B' : HomotopySpectrum.{v, u₃} G} {U V V' W : ComplexRep G}

/-- The element of the direct limit which is represented by a class in `[S^V ∧ X, B(V)]⁰_G`. -/
def rep (c : HoMap (susp V X) (B.space V)) : SpectrumClasses X B :=
  cls (T := (B.system X).toStableSystem) c

theorem rep_eq_rep_iff {c : HoMap (susp V X) (B.space V)} {d : HoMap (susp V' X) (B.space V')} :
    rep c = rep d ↔ ∃ (U U' W : ComplexRep G) (e : (U.prod V).Iso W) (e' : (U'.prod V').Iso W),
      B.str e ⊚ stabHo e c = B.str e' ⊚ stabHo e' d := cls_eq_cls_iff

@[simp]
theorem rep_str_stabHo (e : (U.prod V).Iso W) (c : HoMap (susp V X) (B.space V)) :
    rep (B.str e ⊚ stabHo e c) = rep c :=
  cls_map (T := (B.system X).toStableSystem) e c

theorem exists_rep_eq (z : SpectrumClasses X B) :
    ∃ (V : ComplexRep G) (c : HoMap (susp V X) (B.space V)), rep c = z := by
  obtain ⟨M, c, h⟩ := StableSystem.exists_cls_eq z
  exact ⟨_, c, h⟩

theorem rep_add (c d : HoMap (susp ((line G).prod V) X) (B.space _)) :
    rep (c + d) = (rep c + rep d : SpectrumClasses X B) :=
  AdditiveSystem.cls_add (T := B.system X) c d

theorem rep_zero (V : ComplexRep G) :
    rep (zero (susp V X) (B.space V)) = (0 : SpectrumClasses X B) := by
  let e : ((line G).prod V).Iso ((line G).prod V) := .refl _
  rw [← rep_str_stabHo e, stabHo, hoRight_zero, zero_comp, comp_zero]
  exact AdditiveSystem.cls_zero (T := B.system X)

/-- A representative of the zero element is null-homotopic after a suspension. -/
theorem exists_eq_zero {c : HoMap (susp V X) (B.space V)} (h : (rep c : SpectrumClasses X B) = 0) :
    ∃ (U W : ComplexRep G) (e : (U.prod V).Iso W), B.str e ⊚ stabHo e c = zero _ _ := by
  rw [← rep_zero V] at h
  obtain ⟨U, W, e, h⟩ := StableSystem.exists_map_eq h
  refine ⟨U, W, e, h.trans ?_⟩
  change B.str e ⊚ stabHo e (zero _ _) = _
  rw [stabHo, hoRight_zero, zero_comp, comp_zero]

/-! ### Functoriality -/

/-- The map `lim [S^V ∧ X, B(V)] → lim [S^V ∧ X', B'(V)]` as a function; see
`TopComb.SpectrumClasses.map`. -/
def mapFun (α : HoMap X' X) (β : Hom B B') : SpectrumClasses X B → SpectrumClasses X' B' :=
  limMap (T := (B.system X).toStableSystem) (T' := (B'.system X').toStableSystem)
    (fun V (c : HoMap (susp V X) (B.space V)) ↦ β.app V ⊚ c ⊚ hoRight (repSphere G V) α)
    fun {U V W} e (c : HoMap (susp V X) (B.space V)) ↦ by
      change β.app W ⊚ (B.str e ⊚ stabHo e c) ⊚ _ = B'.str e ⊚ stabHo e (β.app V ⊚ c ⊚ _)
      rw [stabHo_comp, stabHo_comp_hoRight, comp_assoc, ← comp_assoc, β.comm, comp_assoc]

theorem mapFun_rep (α : HoMap X' X) (β : Hom B B') (c : HoMap (susp V X) (B.space V)) :
    mapFun α β (rep c) = rep (β.app V ⊚ c ⊚ hoRight (repSphere G V) α) :=
  limMap_cls (T := (B.system X).toStableSystem) (T' := (B'.system X').toStableSystem) _ _ c

/-- **The homomorphism** `lim [S^V ∧ X, B(V)] → lim [S^V ∧ X', B'(V)]` of a class `X' → X` and a
morphism `B → B'`. -/
def map (α : HoMap X' X) (β : Hom B B') : SpectrumClasses X B →+ SpectrumClasses X' B' where
  toFun := mapFun α β
  map_zero' := by
    rw [← rep_zero (line G), mapFun_rep, zero_comp, comp_zero, rep_zero]
  map_add' := AdditiveSystem.limMap_add (T := B.system X) (T' := B'.system X') _ _
    fun V (c d : HoMap (susp ((line G).prod V) X) (B.space _)) ↦
      (congrArg (β.app _ ⊚ ·) (add_comp_hoRight α c d)).trans (comp_add _ _ _)

@[simp]
theorem map_rep (α : HoMap X' X) (β : Hom B B') (c : HoMap (susp V X) (B.space V)) :
    map α β (rep c) = rep (β.app V ⊚ c ⊚ hoRight (repSphere G V) α) := mapFun_rep α β c

end SpectrumClasses

end TopComb
