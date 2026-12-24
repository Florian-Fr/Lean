module

public import TopComb.GCW.HopfTheoremLie.Families
public import TopComb.GCW.HopfTheorem.Conjugation
public import TopComb.TransformationGroups.SubgroupSpace.Classes

/-!
# The degree function of an equivariant map

Let `Φ` be a set of subgroups of a topological group `G`, for example the set of the isotropy groups
`H` of `X` for which `WH` is finite, or the set of all closed subgroups. Let `X` and `Y` be
`G`-spaces and `n(H)`, `H ∈ Φ`, integers with `Hⁿ(X^H; ℤ) ≅ ℤ` and `Hⁿ(Y^H; ℤ) ≅ ℤ` for `n = n(H)`.
After a choice of generators, a `G`-map `f : X → Y` has a degree `d(f^H)` for each `H ∈ Φ`
(T. tom Dieck, *Transformation Groups*, p. 126). The generators can be chosen such that conjugate
subgroups have the same degrees. Then the degrees are a function on conjugacy classes.

* `TopComb.HopfOrientationOn`: the choice of the generators `z(H, X)` and `z(H, Y)` for `H ∈ Φ`.
* `TopComb.HopfOrientationOn.degree`: the function `H ↦ d(f^H)` on `Φ`.
* `TopComb.HopfOrientationOn.IsInvariant`, `TopComb.HopfOrientationOn.exists_isInvariant`:
  orientations with the same degrees for conjugate subgroups.
* `TopComb.subgroupClasses Φ`: the classes of the closed subgroups in `Φ`, a subset of the space
  `TopComb.SubgroupClassSpace G` of the conjugacy classes of closed subgroups.
* `TopComb.HopfOrientationOn.degreeFunction`: the degrees as a function on `subgroupClasses Φ`.
-/

@[expose] public section

noncomputable section

open Set Topology

namespace TopComb

variable {G : Type} [Group G]

/-- **Orientations** of `X` and `Y` over a set `Φ` of subgroups (tom Dieck, p. 126): generators
`z(H, X)` of `Hⁿ(X^H; ℤ)` and `z(H, Y)` of `Hⁿ(Y^H; ℤ)` for `H ∈ Φ` and `n = n(H)`. -/
structure HopfOrientationOn (Φ : Set (Subgroup G)) (X Y : Type) [MulAction G X] [MulAction G Y]
    [TopologicalSpace X] [TopologicalSpace Y] (n : Subgroup G → ℕ) where
  /-- The generator `z(H, X)`. -/
  source : ∀ H ∈ Φ, CohomologyOrientation (MulAction.fixedPoints H X) (n H)
  /-- The generator `z(H, Y)`. -/
  target : ∀ H ∈ Φ, CohomologyOrientation (MulAction.fixedPoints H Y) (n H)

variable {X Y : Type} [MulAction G X] [MulAction G Y] [TopologicalSpace X] [TopologicalSpace Y]
  {n : Subgroup G → ℕ} {Φ Ψ : Set (Subgroup G)}

namespace HopfOrientationOn

/-- Orientations over `Φ` restrict to subsets of `Φ`. -/
def restrict (O : HopfOrientationOn Φ X Y n) (h : Ψ ⊆ Φ) : HopfOrientationOn Ψ X Y n :=
  ⟨fun H hH ↦ O.source H (h hH), fun H hH ↦ O.target H (h hH)⟩

variable (O : HopfOrientationOn Φ X Y n)

/-- The degree function `H ↦ d(f^H)` of a `G`-map `f`, for `H ∈ Φ`. -/
def degree (f : GMap G X Y) (H : Φ) : ℤ :=
  mapDegree (O.source H H.2) (O.target H H.2) (f.fixed H)

@[simp] theorem degree_restrict (h : Ψ ⊆ Φ) (f : GMap G X Y) (H : Ψ) :
    (O.restrict h).degree f H = O.degree f ⟨H, h H.2⟩ := rfl

/-- `(f^H)^* z(H, Y) = d(f^H) z(H, X)`. -/
theorem degree_spec (f : GMap G X Y) (H : Φ) :
    integralPullback (f.fixed H) (n H) (O.target H H.2).generator =
      O.degree f H • (O.source H H.2).generator :=
  mapDegree_spec _ _ _

/-- `G`-homotopic maps have the same degrees. -/
theorem degree_eq_of_isGHomotopic {f₀ f₁ : GMap G X Y} (h : IsGHomotopic G f₀.1 f₁.1) :
    O.degree f₀ = O.degree f₁ := by
  obtain ⟨F, hG, hF0, hF1⟩ := h
  refine funext fun H ↦ mapDegree_eq_of_homotopic _ _ ⟨?_⟩
  exact
    { toFun := fun p ↦ ⟨F (p.1, p.2), fun l ↦
        (hG l p.1 p.2).symm.trans (congrArg (fun x ↦ F (p.1, x)) (p.2.2 l))⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun x ↦ Subtype.ext (hF0 x)
      map_one_left := fun x ↦ Subtype.ext (hF1 x) }

section Conjugation

variable [ContinuousConstSMul G X] [ContinuousConstSMul G Y]

/-- If two `G`-maps have the same degree on `X^H`, they have the same degree on `X^L` for the groups
`L` which are conjugate to `H`. -/
theorem degree_eq_of_conj {H L : Φ} (hn : n L = n H) (g : G) (h : mapConjSubgroup g L = H)
    {f f' : GMap G X Y} (hd : O.degree f H = O.degree f' H) : O.degree f L = O.degree f' L := by
  obtain ⟨oX, oY, ho⟩ := HopfOrientation.exists_transport (X := X) (Y := Y) g h (q := n H)
    hn (O.source L L.2) (O.target L L.2)
  refine (ho f).symm.trans (Eq.trans ?_ (ho f'))
  rw [mapDegree_eq_iff, (O.target H H.2).eq_smul_generator oY.generator, map_zsmul, map_zsmul,
    (mapDegree_eq_iff (O.source H H.2) (O.target H H.2) _ _).1 hd]

/-- The degrees at conjugate subgroups vanish at the same time. -/
theorem degree_eq_zero_of_conj {H L : Φ} (hn : n L = n H) (g : G) (h : mapConjSubgroup g L = H)
    {f : GMap G X Y} (hd : O.degree f H = 0) : O.degree f L = 0 := by
  obtain ⟨oX, oY, ho⟩ := HopfOrientation.exists_transport (X := X) (Y := Y) g h (q := n H)
    hn (O.source L L.2) (O.target L L.2)
  have h1 : integralPullback (f.fixed H) (n H) (O.target H H.2).generator = 0 :=
    (O.degree_spec f H).trans (by rw [hd, zero_smul])
  refine (ho f).symm.trans ?_
  change oX (integralPullback (f.fixed H) (n H) oY.generator) = 0
  rw [(O.target H H.2).eq_smul_generator oY.generator, map_zsmul, h1]
  exact (congrArg oX (zsmul_zero _)).trans (map_zero _)

/-- The orientations are **invariant** if every `G`-map has the same degree at conjugate subgroups:
`d(f^H) = d(f^L)` for `(H) = (L)` (tom Dieck, p. 126). -/
def IsInvariant (O : HopfOrientationOn Φ X Y n) : Prop :=
  ∀ (g : G) (H L : Φ), mapConjSubgroup g H = L → ∀ f : GMap G X Y, O.degree f L = O.degree f H

include O in
/-- **Orientations which are constant on conjugacy classes** (tom Dieck, p. 126). If `X` and `Y`
can be oriented over `Φ`, and `Φ` and the function `n` are invariant under conjugation, there are
orientations such that `d(f^H) = d(f^L)` for all `G`-maps `f` and all conjugate `H` and `L` in
`Φ`. -/
theorem exists_isInvariant (hΦ : ∀ (g : G), ∀ H ∈ Φ, mapConjSubgroup g H ∈ Φ)
    (hn : ∀ (g : G), ∀ H ∈ Φ, n (mapConjSubgroup g H) = n H) :
    ∃ O' : HopfOrientationOn Φ X Y n, O'.IsInvariant := by
  let S : Setoid (Subgroup G) :=
    { r := fun H L ↦ ∃ g, mapConjSubgroup g H = L
      iseqv :=
        { refl := fun H ↦ ⟨1, mapConjSubgroup_one H⟩
          symm := by
            rintro H _ ⟨g, rfl⟩
            exact ⟨g⁻¹, mapConjSubgroup_inv_mapConjSubgroup g H⟩
          trans := by
            rintro H _ _ ⟨g, rfl⟩ ⟨g', rfl⟩
            exact ⟨g' * g, mapConjSubgroup_mul g' g H⟩ } }
  let r : Subgroup G → Subgroup G := fun H ↦ (Quotient.mk S H).out
  have hr (H : Subgroup G) : ∃ g, mapConjSubgroup g (r H) = H := Quotient.mk_out (s := S) H
  have hφ (H : Subgroup G) (hH : H ∈ Φ) : r H ∈ Φ := by
    obtain ⟨g, hg⟩ := hr H
    rw [show r H = mapConjSubgroup g⁻¹ H by
      conv_rhs => rw [← hg]
      exact (mapConjSubgroup_inv_mapConjSubgroup g _).symm]
    exact hΦ _ _ hH
  have hnr (H : Subgroup G) (hH : H ∈ Φ) : n (r H) = n H := by
    obtain ⟨g, hg⟩ := hr H
    exact (hn g (r H) (hφ H hH)).symm.trans (congrArg n hg)
  have ht (H : Subgroup G) (hH : H ∈ Φ) :=
    HopfOrientation.exists_transport (X := X) (Y := Y) (hr H).choose (hr H).choose_spec (hnr H hH)
      (O.source (r H) (hφ H hH)) (O.target (r H) (hφ H hH))
  let O' : HopfOrientationOn Φ X Y n :=
    { source := fun H hH ↦ (ht H hH).choose
      target := fun H hH ↦ (ht H hH).choose_spec.choose }
  have hO (H : Φ) (f : GMap G X Y) : O'.degree f H = O.degree f ⟨r H, hφ H H.2⟩ :=
    (ht H H.2).choose_spec.choose_spec f
  refine ⟨O', fun g H L h f ↦ ?_⟩
  rw [hO, hO]
  exact congrArg _ (Subtype.ext (congrArg Quotient.out (Quotient.sound (s := S)
    (S.symm ⟨g, h⟩))))

end Conjugation

end HopfOrientationOn

section Classes

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- The conjugacy classes of the closed subgroups which belong to `Φ`. -/
def subgroupClasses (Φ : Set (Subgroup G)) : Set (SubgroupClassSpace G) :=
  SubgroupClassSpace.mk '' {H | H.toSubgroup ∈ Φ}

theorem mk_mem_subgroupClasses {H : SubgroupSpace G} (hH : H.toSubgroup ∈ Φ) :
    SubgroupClassSpace.mk H ∈ subgroupClasses Φ := ⟨H, hH, rfl⟩

namespace HopfOrientationOn

variable (O : HopfOrientationOn Φ X Y n)

/-- **The degree function of a `G`-map** on the conjugacy classes of the closed subgroups in `Φ`, an
element of `C(Φ; ℤ)` (tom Dieck, p. 130). Its value at `(H)` is computed with a representative; for
invariant orientations all representatives give the same value (`degreeFunction_mk`). -/
def degreeFunction (f : GMap G X Y) (c : subgroupClasses Φ) : ℤ :=
  O.degree f ⟨_, c.2.choose_spec.1⟩

/-- The value of the degree function at the class of `H` is `d(f^H)`. -/
theorem degreeFunction_mk (hO : O.IsInvariant) (f : GMap G X Y) {H : SubgroupSpace G}
    (hH : H.toSubgroup ∈ Φ) :
    O.degreeFunction f ⟨_, mk_mem_subgroupClasses hH⟩ = O.degree f ⟨_, hH⟩ := by
  obtain ⟨g, hg⟩ := SubgroupClassSpace.mk_eq_mk_iff.1
    (mk_mem_subgroupClasses (Φ := Φ) hH).choose_spec.2
  exact hO g ⟨_, hH⟩ ⟨_, _⟩ (congrArg SubgroupSpace.toSubgroup hg) f

/-- `G`-homotopic maps have the same degree function. -/
theorem degreeFunction_eq_of_isGHomotopic {f₀ f₁ : GMap G X Y} (h : IsGHomotopic G f₀.1 f₁.1) :
    O.degreeFunction f₀ = O.degreeFunction f₁ :=
  funext fun _ ↦ congrFun (O.degree_eq_of_isGHomotopic h) _

end HopfOrientationOn

end Classes

end TopComb
