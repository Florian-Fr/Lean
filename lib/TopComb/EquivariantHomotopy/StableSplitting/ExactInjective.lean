module

public import TopComb.EquivariantHomotopy.StableTheory.StableExact

/-!
# Injectivity from the exact sequence of a mapping cone

Let `f : X → Y` be a pointed `G`-map with mapping cone `C(f)` and let `A` be a pointed `G`-space.
The exact sequence `ω₀ᴳ(A; X) → ω₀ᴳ(A; Y) → ω₀ᴳ(A; C(f))` continues to the left with
`ω₀ᴳ(S¹ ∧ A; Y) → ω₀ᴳ(S¹ ∧ A; C(f)) → ω₀ᴳ(S¹ ∧ A; S¹ ∧ X) ≅ ω₀ᴳ(A; X)`. The part of this statement
which is needed for the splitting theorem is proved here: if the first of these maps is surjective,
then `ω₀ᴳ(A; X) → ω₀ᴳ(A; Y)` is injective
(`TopComb.StableClasses.mapHom_injective_of_surjective`).

For the proof let `h : S^V ∧ A → S^V ∧ X` be a map with a null-homotopy of `(S^V ∧ f) h`. The cone
over `h` and the null-homotopy form a map `S¹ ∧ S^V ∧ A → S^V ∧ C(f)`, whose composite with the
map `C(f) → S¹ ∧ X` which collapses `Y` is homotopic to the suspension of `h`.
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval OnePoint TauCeti

namespace TopComb

variable {G : Type*} [Group G] {A X Y : Type*} [TopologicalSpace A] [MulAction G A] {a₀ : A}
  {ha₀ : ∀ g : G, g • a₀ = a₀} [TopologicalSpace X] [MulAction G X] {x₀ : X}
  (hx₀ : ∀ g : G, g • x₀ = x₀) [TopologicalSpace Y] [MulAction G Y] {y₀ : Y}
  (hy₀ : ∀ g : G, g • y₀ = y₀) (f : PointedEquivariantMap G X Y x₀ y₀)

namespace MappingCone

/-- The pointed `G`-map `X → C(f)`, `x ↦ [x, s]`. -/
def coneLevel (s : I) : PointedEquivariantMap G X (MappingCone hx₀ f) x₀ (base hx₀ f) :=
  ⟨⟨⟨fun x ↦ cone hx₀ f x s, (continuous_cone hx₀ f).comp (.prodMk_left s)⟩, fun _ _ ↦ rfl⟩,
    cone_pt hx₀ f s⟩

theorem coneLevel_apply (s : I) (x : X) : (coneLevel hx₀ f s).1 x = cone hx₀ f x s := rfl

theorem continuous_coneLevel :
    Continuous fun p : I × X ↦ (coneLevel hx₀ f p.1).1 p.2 :=
  (continuous_cone hx₀ f).comp continuous_swap

theorem coneLevel_zero : coneLevel hx₀ f 0 = .const x₀ (smul_base hx₀ f) :=
  Subtype.ext (EquivariantMap.ext (cone_zero hx₀ f))

theorem coneLevel_one : coneLevel hx₀ f 1 = (incl hx₀ f).comp f :=
  Subtype.ext (EquivariantMap.ext (cone_one hx₀ f))

end MappingCone

open MappingCone

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [DistribMulAction G V]

/-- The composite of `S^V ∧ X → S^V ∧ C(f)`, `v ∧ x ↦ v ∧ [x, s]`, with the collapse map inserts the
coordinate `s`. -/
theorem smashCollapse_coneLevel (s : I) (z : RepSuspension G V hx₀) :
    (smashCollapse hx₀ f V).1 ((repSmashMap hx₀ (smul_base hx₀ f) V (coneLevel hx₀ f s)).1 z) =
      (twistMap hx₀ (TrivialRep G 1) V).1 (Smash.mk (lineCoord G s) z) := by
  induction z using RepSuspension.induction with
  | hbase => rw [(repSmashMap hx₀ (smul_base hx₀ f) V (coneLevel hx₀ f s)).2,
      (smashCollapse hx₀ f V).2, Smash.mk_right, (twistMap hx₀ (TrivialRep G 1) V).2]
  | hmk v x => rw [twistMap_mk]; rfl

/-- The map `(a, t) ↦ min((2 - a) t, 1)`, a homotopy from `min(2 t, 1)` to `t`. -/
def doublingPath : C(I × I, I) :=
  ⟨fun p ↦ projIcc 0 1 zero_le_one ((2 - (p.1 : ℝ)) * p.2), by fun_prop⟩

theorem doublingPath_zero_left (t : I) : doublingPath (0, t) = firstHalf t :=
  congrArg (projIcc (0 : ℝ) 1 zero_le_one) (by simp)

theorem doublingPath_one_left (t : I) : doublingPath (1, t) = t := by
  refine (congrArg (projIcc (0 : ℝ) 1 zero_le_one) ?_).trans (projIcc_val zero_le_one t)
  change (2 - ((1 : I) : ℝ)) * t = t
  rw [Icc.coe_one]
  ring

theorem doublingPath_zero_right (a : I) : doublingPath (a, 0) = 0 :=
  projIcc_of_le_left (zero_le_one : (0 : ℝ) ≤ 1) (by simp)

theorem doublingPath_one_right (a : I) : doublingPath (a, 1) = 1 :=
  projIcc_of_right_le (zero_le_one : (0 : ℝ) ≤ 1) (by
    change (1 : ℝ) ≤ (2 - (a : ℝ)) * ((1 : I) : ℝ)
    rw [Icc.coe_one]
    linarith [a.2.2])

variable {hx₀ hy₀}

/-- If the composite of `h : S^V ∧ A → S^V ∧ X` with `S^V ∧ f` is null-homotopic, then the
suspension of `h` factors up to homotopy through the collapse map `S^V ∧ C(f) → S^V ∧ S¹ ∧ X`. -/
theorem exists_smashCollapse_homotopic (h : PointedEquivariantMap G (RepSuspension G V ha₀)
      (RepSuspension G V hx₀) Smash.base Smash.base)
    (hf : PointedEquivariantHomotopic ((repSmashMap hx₀ hy₀ V f).comp h)
      (.const Smash.base Smash.smul_base)) :
    ∃ k : PointedEquivariantMap G (RepSuspension G V (suspBase (TrivialRep G 1) ha₀))
        (RepSuspension G V (smul_base hx₀ f)) Smash.base Smash.base,
      PointedEquivariantHomotopic ((smashCollapse hx₀ f V).comp k)
        (suspendMap (TrivialRep G 1) h) := by
  obtain ⟨H, hH⟩ := hf
  let L (s : I) := repSmashMap hx₀ (smul_base hx₀ f) V (coneLevel hx₀ f s)
  let P := repSmashMap hy₀ (smul_base hx₀ f) V (incl hx₀ f)
  have hL0 (z) : (L 0).1 z = Smash.base :=
    congrArg (fun r : PointedEquivariantMap G _ _ _ _ ↦ r.1 z)
      ((congrArg (repSmashMap _ _ V) (coneLevel_zero hx₀ f)).trans repSmashMap_const)
  have hL1 (z) : (L 1).1 z = P.1 ((repSmashMap hx₀ hy₀ V f).1 z) :=
    congrArg (fun r : PointedEquivariantMap G _ _ _ _ ↦ r.1 z)
      ((congrArg (repSmashMap _ _ V) (coneLevel_one hx₀ f)).trans (repSmashMap_comp _ _))
  let F (t : I) (z : RepSuspension G V ha₀) : RepSuspension G V (smul_base hx₀ f) :=
    if 2 * (t : ℝ) ≤ 1 then (L (firstHalf t)).1 (h.1 z) else P.1 (H (secondHalf t, z))
  have hF1 (t : I) (z) (ht : 2 * (t : ℝ) ≤ 1) :
      F t z = (L (firstHalf t)).1 (h.1 z) := ite_eq_left ht
  have hF2 (t : I) (z) (ht : ¬ 2 * (t : ℝ) ≤ 1) :
      F t z = P.1 (H (secondHalf t, z)) := ite_eq_right ht
  have hFc : Continuous fun p : I × RepSuspension G V ha₀ ↦ F p.1 p.2 := by
    refine Continuous.if_le ?_ ?_ (by fun_prop) continuous_const fun p hp ↦ ?_
    · exact (continuous_repSmashMap_family (continuous_coneLevel hx₀ f)).comp
        ((firstHalf.continuous.comp continuous_fst).prodMk (h.1.continuous.comp continuous_snd))
    · exact P.1.continuous.comp (H.continuous.comp
        ((secondHalf.continuous.comp continuous_fst).prodMk continuous_snd))
    · rw [firstHalf_of_le hp.ge, secondHalf_of_le hp.le, H.apply_zero]
      exact hL1 _
  have hF0 (z) : F 0 z = Smash.base := by
    rw [hF1 0 z (by simp), firstHalf_zero]
    exact hL0 _
  have hFe (z) : F 1 z = Smash.base := by
    rw [hF2 1 z (by norm_num), secondHalf_one, H.apply_one]
    exact P.2
  let k := lineDesc (suspBase V ha₀) Smash.smul_base F hFc
    (fun g t z ↦ by
      by_cases ht : 2 * (t : ℝ) ≤ 1
      · rw [hF1 _ _ ht, hF1 _ _ ht, h.1.map_smul, (L _).1.map_smul]
      · rw [hF2 _ _ ht, hF2 _ _ ht, H.map_smul, P.1.map_smul]) hF0 hFe
    (fun t ↦ by
      by_cases ht : 2 * (t : ℝ) ≤ 1
      · rw [hF1 _ _ ht, h.2, (L _).2]
      · rw [hF2 _ _ ht, hH, P.2])
  have hk : PointedEquivariantHomotopic ((smashCollapse hx₀ f V).comp k)
      ((suspendMap (TrivialRep G 1) h).comp (twistMap ha₀ (TrivialRep G 1) V)) := by
    refine line_homotopic_of Smash.smul_base (fun a t z ↦ (twistMap hx₀ (TrivialRep G 1) V).1
      (Smash.mk (lineCoord G (doublingPath (a, t))) (h.1 z))) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact (twistMap hx₀ (TrivialRep G 1) V).1.continuous.comp (Collapse.continuous_mk.comp
        ((continuous_lineCoord.comp (doublingPath.continuous.comp
          (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))).prodMk
            (h.1.continuous.comp (continuous_snd.comp continuous_snd))))
    · intro g a t z
      rw [h.1.map_smul, ← (twistMap hx₀ (TrivialRep G 1) V).1.map_smul]
      exact congrArg (fun s ↦ (twistMap hx₀ (TrivialRep G 1) V).1 (Smash.mk s (g • h.1 z)))
        (trivialRep_smul g _).symm
    · intro a z
      rw [doublingPath_zero_right, lineCoord_zero, Smash.mk_left,
        (twistMap hx₀ (TrivialRep G 1) V).2]
    · intro a z
      rw [doublingPath_one_right, lineCoord_one, Smash.mk_left,
        (twistMap hx₀ (TrivialRep G 1) V).2]
    · intro a t
      rw [h.2, Smash.mk_right, (twistMap hx₀ (TrivialRep G 1) V).2]
    · intro t z
      rw [doublingPath_zero_left]
      refine Eq.trans ?_ (congrArg (smashCollapse hx₀ f V).1 (lineDesc_mk _ _ F _ _ _ _ _ t z)).symm
      by_cases ht : 2 * (t : ℝ) ≤ 1
      · rw [hF1 _ _ ht]
        exact (smashCollapse_coneLevel hx₀ f _ _).symm
      · rw [hF2 _ _ ht, firstHalf_of_le (not_le.1 ht).le, lineCoord_one, Smash.mk_left,
          (twistMap hx₀ (TrivialRep G 1) V).2]
        exact (smashCollapse_incl hx₀ hy₀ f _).symm
    · intro t z
      rw [doublingPath_one_left]
      exact (suspendMap_twistMap h (lineCoord G t) z).symm
  exact ⟨k.comp (twistMap ha₀ V (TrivialRep G 1)),
    homotopic_of_comp_inverse hk (twistMap_comp_twistMap ha₀)⟩

/-- **Injectivity from the exact sequence**: if `ω₀ᴳ(S¹ ∧ A; Y) → ω₀ᴳ(S¹ ∧ A; C(f))` is surjective,
then `ω₀ᴳ(A; X) → ω₀ᴳ(A; Y)` is injective. -/
theorem StableClasses.mapHom_injective_of_surjective
    (hs : Function.Surjective (mapHom (.id G Smash.base) (incl hx₀ f) :
      StableClasses (suspBase (TrivialRep G 1) ha₀) hy₀ →+
        StableClasses (suspBase (TrivialRep G 1) ha₀) (smul_base hx₀ f))) :
    Function.Injective
      (mapHom (.id G a₀) f : StableClasses ha₀ hx₀ →+ StableClasses ha₀ hy₀) := by
  refine (injective_iff_map_eq_zero _).2 fun z hz ↦ ?_
  obtain ⟨M, c, rfl⟩ := exists_stableClass_eq z
  rw [mapHom_apply, map_stableClass, ← stableClass_zeroClass (V := M.Space)] at hz
  obtain ⟨U, hU⟩ := exists_stab_eq hz
  have hr : ∀ (g : G) p, LinearEquiv.refl ℂ (U.Space × M.Space) (g • p) =
    g • LinearEquiv.refl ℂ (U.Space × M.Space) p := fun _ _ ↦ rfl
  rw [← stableClass_stab hr c]
  have hU' : repClassesMap (U.Space × M.Space) (.id G a₀) f
      (stab (LinearEquiv.refl ℂ (U.Space × M.Space)) hr c) =
        zeroClass Smash.base Smash.smul_base :=
    ((stabClasses_repClassesMap _ hr _ _ c).symm.trans hU).trans (stabClasses_zeroClass _ hr)
  generalize stab (LinearEquiv.refl ℂ (U.Space × M.Space)) hr c = d at hU' ⊢
  induction d using Quotient.inductionOn with
  | h h =>
    have hh : PointedEquivariantHomotopic ((repSmashMap hx₀ hy₀ _ f).comp h)
        (.const Smash.base Smash.smul_base) := by
      have := Quotient.exact hU'
      rwa [repSmashMap_id] at this
    obtain ⟨k, hk⟩ := exists_smashCollapse_homotopic f h hh
    refine injective_suspend (TrivialRep G 1) ?_
    obtain ⟨y, hy⟩ := hs (stableClass (.mk k))
    have h1 : StableClasses.map (.id G Smash.base) (coneCollapse hx₀ f)
        (stableClass (.mk k) : StableClasses (suspBase (TrivialRep G 1) ha₀) (smul_base hx₀ f)) =
          (0 : StableClasses (suspBase (TrivialRep G 1) ha₀) (suspBase (TrivialRep G 1) hx₀)) := by
      have h2 : (coneCollapse hx₀ f).comp (incl hx₀ f) = .const y₀ Smash.smul_base :=
        Subtype.ext (EquivariantMap.ext (coneCollapse_incl hx₀ f))
      rw [← hy, mapHom_apply, map_map, h2, map_const_right]
    have h3 : StableClasses.map (.id G Smash.base) (coneCollapse hx₀ f)
        (stableClass (.mk k) : StableClasses (suspBase (TrivialRep G 1) ha₀) (smul_base hx₀ f)) =
          suspend (TrivialRep G 1) (stableClass (.mk h) : StableClasses ha₀ hx₀) := by
      refine ((map_stableClass_of _ _ _).trans (congrArg stableClass ?_)).trans
        (suspend_stableClass (TrivialRep G 1) (PointedEquivariantHomotopyClasses.mk h)).symm
      refine Eq.trans ?_ (Quotient.sound hk)
      rw [repClassesMap_mk, repSmashMap_id]
      rfl
    exact (h3.symm.trans h1).trans (suspendEquiv (TrivialRep G 1)).map_zero.symm

end TopComb
