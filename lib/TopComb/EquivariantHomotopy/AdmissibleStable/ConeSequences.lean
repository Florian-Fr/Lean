module

public import TopComb.EquivariantHomotopy.AdmissibleStable.SuspensionMaps
public import TopComb.EquivariantHomotopy.StableTheory.StableExact

/-!
# Exact sequences of mapping cones for the stable groups over a class of representations

Let `𝒜` be a class of complex representations of a group `G`, and let `f : X → Y` be a map of
pointed `G`-spaces with mapping cone `C(f)`. For each pointed `G`-space `A` the sequences

* `ω₀ᴳ(A; X) → ω₀ᴳ(A; Y) → ω₀ᴳ(A; C(f))` (`TopComb.StableClassesOver.exact_right`),
* `ω₀ᴳ(C(f); A) → ω₀ᴳ(Y; A) → ω₀ᴳ(X; A)` (`TopComb.StableClassesOver.exact_left`)

of the groups over the class `𝒜` are exact (T. tom Dieck, *Transformation Groups*, de Gruyter, 1987,
Proposition (6.3), p. 142). The same holds after suspension of the spaces with a representation
sphere (`TopComb.StableClassesOver.exact_right_smash`,
`TopComb.StableClassesOver.exact_left_smash`).
The arguments on representatives are those for the class of all representations.
-/

@[expose] public section

noncomputable section

open Set Topology OnePoint TauCeti

universe v

namespace TopComb

open ComplexRep AdmissibleReps StableSystem AdditiveSystem MappingCone

variable {G : Type v} [Group G] {𝒜 : AdmissibleReps G}
  {A X Y : Type*} [TopologicalSpace A] [MulAction G A] {a₀ : A}
  {ha₀ : ∀ g : G, g • a₀ = a₀} [TopologicalSpace X] [MulAction G X] {x₀ : X}
  {hx₀ : ∀ g : G, g • x₀ = x₀} [TopologicalSpace Y] [MulAction G Y] {y₀ : Y}
  {hy₀ : ∀ g : G, g • y₀ = y₀}

/-- A class which represents `0` becomes the class of the constant map after stabilization in the
class `𝒜`. -/
theorem exists_stab_eq_zeroClass {V : ComplexRep G} {hV : V ∈ 𝒜} {c : RepClasses hx₀ hy₀ V}
    (h : (stableClassOver hV c : StableClassesOver 𝒜 hx₀ hy₀) = 0) :
    ∃ (U W : ComplexRep G) (_ : W ∈ 𝒜) (e : (U.prod V).Iso W),
      stab e.toEquiv e.map_smul c = zeroClass Smash.base Smash.smul_base := by
  rw [← stableClassOver_zeroClass hV] at h
  obtain ⟨U, W, hW, e, he⟩ :=
    exists_map_eq_of_clsOver_eq (T := (stableMapSystem hx₀ hy₀).toStableSystem) h
  exact ⟨U, W, hW, e, he.trans (stabClasses_zeroClass e.real e.map_smul)⟩

namespace StableClassesOver

variable (f : PointedEquivariantMap G X Y x₀ y₀)

/-- **Exactness in the second variable**: `ω₀ᴳ(A; X) → ω₀ᴳ(A; Y) → ω₀ᴳ(A; C(f))` is exact. -/
theorem exact_right : Function.Exact
    (mapHom (.id G a₀) f : StableClassesOver 𝒜 ha₀ hx₀ →+ StableClassesOver 𝒜 ha₀ hy₀)
    (mapHom (.id G a₀) (incl hx₀ f) : _ →+ StableClassesOver 𝒜 ha₀ (smul_base hx₀ f)) := by
  intro z
  constructor
  · intro hz
    induction z using stableClassOver_induction with | _ V hV c
    rw [mapHom_stableClassOver] at hz
    obtain ⟨U, W, hW, e, he⟩ := exists_stab_eq_zeroClass hz
    rw [← stableClassOver_stab hW e c]
    have he' : repClassesMap W (.id G a₀) (incl hx₀ f) (stab e.toEquiv e.map_smul c) =
        zeroClass Smash.base Smash.smul_base :=
      (stabClasses_repClassesMap e.real e.map_smul _ _ c).symm.trans he
    generalize stab e.toEquiv e.map_smul c = d at he' ⊢
    induction d using Quotient.inductionOn with
    | h h =>
      have hh : PointedEquivariantHomotopic
          ((repSmashMap hy₀ (smul_base hx₀ f) W (incl hx₀ f)).comp h)
          (.const Smash.base Smash.smul_base) := by
        have := Quotient.exact he'
        rwa [repSmashMap_id] at this
      obtain ⟨k, hk⟩ := exists_suspendMap_homotopic f h hh
      obtain ⟨w, hw⟩ := (bijective_suspendHom (memReal_trivialRep 1) (hx₀ := ha₀) (hy₀ := hx₀)).2
        (stableClassOver hW (.mk k))
      refine ⟨w, injective_suspendHom (memReal_trivialRep 1) ?_⟩
      rw [suspendHom_mapHom, hw]
      refine ((mapHom_stableClassOver _ _ hW _).trans (congrArg _ ?_)).trans
        (suspendHom_stableClassOver (TrivialRep G 1) hW
          (PointedEquivariantHomotopyClasses.mk h)).symm
      refine Eq.trans ?_ (Quotient.sound hk)
      rw [repSmashMap_id, repClassesMap_mk, repSmashMap_id]
      rfl
  · rintro ⟨w, rfl⟩
    rw [mapHom_mapHom, mapHom_congr (.refl _) (incl_comp_homotopic hx₀ f), mapHom_const_right]
    rfl

/-- **Exactness in the first variable**: `ω₀ᴳ(C(f); A) → ω₀ᴳ(Y; A) → ω₀ᴳ(X; A)` is exact. -/
theorem exact_left : Function.Exact
    (mapHom (incl hx₀ f) (.id G a₀) : StableClassesOver 𝒜 (smul_base hx₀ f) ha₀ →+
      StableClassesOver 𝒜 hy₀ ha₀)
    (mapHom f (.id G a₀) : _ →+ StableClassesOver 𝒜 hx₀ ha₀) := by
  intro z
  constructor
  · intro hz
    induction z using stableClassOver_induction with | _ V hV c
    rw [mapHom_stableClassOver] at hz
    obtain ⟨U, W, hW, e, he⟩ := exists_stab_eq_zeroClass hz
    rw [← stableClassOver_stab hW e c]
    have he' : repClassesMap W f (.id G a₀) (stab e.toEquiv e.map_smul c) =
        zeroClass Smash.base Smash.smul_base :=
      (stabClasses_repClassesMap e.real e.map_smul _ _ c).symm.trans he
    generalize stab e.toEquiv e.map_smul c = d at he' ⊢
    induction d using Quotient.inductionOn with
    | h h =>
      have hh : PointedEquivariantHomotopic (h.comp (repSmashMap hx₀ hy₀ W f))
          (.const Smash.base Smash.smul_base) := by
        have := Quotient.exact he'
        rwa [repSmashMap_id] at this
      obtain ⟨H, hH⟩ := exists_extension hx₀ f Smash.smul_base h hh
      refine ⟨stableClassOver hW (.mk H),
        (mapHom_stableClassOver _ _ hW _).trans (congrArg _ ?_)⟩
      rw [repClassesMap_mk, hH, repSmashMap_id]
      rfl
  · rintro ⟨w, rfl⟩
    rw [mapHom_mapHom, mapHom_congr (incl_comp_homotopic hx₀ f) (.refl _), mapHom_const_left]
    rfl

variable (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [DistribMulAction G W]

/-- Exactness of `ω₀ᴳ(A; S^W ∧ X) → ω₀ᴳ(A; S^W ∧ Y) → ω₀ᴳ(A; S^W ∧ C(f))`. -/
theorem exact_right_smash : Function.Exact
    (mapHom (.id G a₀) (repSmashMap hx₀ hy₀ W f) :
      StableClassesOver 𝒜 ha₀ (suspBase W hx₀) →+ StableClassesOver 𝒜 ha₀ (suspBase W hy₀))
    (mapHom (.id G a₀) (repSmashMap hy₀ (smul_base hx₀ f) W (incl hx₀ f)) : _ →+
      StableClassesOver 𝒜 ha₀ (suspBase W (smul_base hx₀ f))) := by
  intro z
  constructor
  · intro hz
    refine (exact_right (repSmashMap hx₀ hy₀ W f) z).1 ?_
    rw [← smashCone_comp_smashMap_incl (hs₀ := onePoint_smul_infty) (hy₀ := hy₀) hx₀ f]
    have h := mapHom_mapHom (hx₀' := ha₀) (hx₀'' := ha₀) (hy₀' := suspBase W (smul_base hx₀ f))
      (hy₀'' := smul_base _ _) (.id G a₀) (repSmashMap hy₀ (smul_base hx₀ f) W (incl hx₀ f))
      (.id G a₀) (smashCone hx₀ f onePoint_smul_infty hy₀) z
    exact h.symm.trans ((congrArg _ hz).trans (map_zero _))
  · rintro ⟨w, rfl⟩
    rw [mapHom_mapHom, ← repSmashMap_comp,
      mapHom_congr (.refl _) (repSmashMap_homotopic (hy₀ := smul_base hx₀ f)
        (incl_comp_homotopic hx₀ f)), repSmashMap_const, mapHom_const_right]
    rfl

/-- Exactness of `ω₀ᴳ(S^W ∧ C(f); A) → ω₀ᴳ(S^W ∧ Y; A) → ω₀ᴳ(S^W ∧ X; A)`. -/
theorem exact_left_smash : Function.Exact
    (mapHom (repSmashMap hy₀ (smul_base hx₀ f) W (incl hx₀ f)) (.id G a₀) :
      StableClassesOver 𝒜 (suspBase W (smul_base hx₀ f)) ha₀ →+
        StableClassesOver 𝒜 (suspBase W hy₀) ha₀)
    (mapHom (repSmashMap hx₀ hy₀ W f) (.id G a₀) : _ →+
      StableClassesOver 𝒜 (suspBase W hx₀) ha₀) := by
  intro z
  constructor
  · intro hz
    obtain ⟨w, hw⟩ := (exact_left (repSmashMap hx₀ hy₀ W f) z).1 hz
    refine ⟨mapHom (smashCone hx₀ f onePoint_smul_infty hy₀) (.id G a₀) w, ?_⟩
    rw [mapHom_mapHom, smashCone_comp_smashMap_incl (hs₀ := onePoint_smul_infty)
        (hy₀ := hy₀) hx₀ f]
    exact hw
  · rintro ⟨w, rfl⟩
    rw [mapHom_mapHom, ← repSmashMap_comp,
      mapHom_congr (repSmashMap_homotopic (hy₀ := smul_base hx₀ f)
        (incl_comp_homotopic hx₀ f)) (.refl _), repSmashMap_const, mapHom_const_left]
    rfl

end StableClassesOver

end TopComb
