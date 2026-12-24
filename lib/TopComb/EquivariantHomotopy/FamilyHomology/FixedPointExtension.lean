module

public import TopComb.EquivariantHomotopy.FamilyHomology.JoinRetraction
public import TopComb.EquivariantHomotopy.FamilyHomology.ParacompactNumerable
public import TopComb.GCW.Weyl

/-!
# Extension of maps from the fixed point set

Let `H` be a subgroup of a compact group `G` and `X` a Hausdorff `G`-space.

* `fixedSaturation H X`: the `G`-subspace `G X^H` of the points whose isotropy group contains a
  conjugate of `H`; it is closed;
* `exists_saturation_extension`: a family of maps `f_t : X^H → Q` with `f_t(g x) = g f_t(x)`
  whenever `x`, `g x ∈ X^H` extends to a family of `G`-maps `G X^H → Q`;
* `IsGNeighborhoodRetract D`: the invariant subspace `D` is a `G`-retract of an open invariant
  neighbourhood;
* `exists_extension_of_neighborhoodRetract`: let `D ⊆ Z` be a closed `G`-neighbourhood retract such
  that `Z ∖ D` has a `G`-map to `B`, and let `Q` have a contraction with parameters in `B`. Then
  every `G`-map `D → Q` extends to `Z`.

These are the two extension steps in the proof of Proposition II.(7.4) of T. tom Dieck,
*Transformation Groups* (de Gruyter, 1987), p. 152.
-/

@[expose] public section

noncomputable section

open Set Function unitInterval Topology MulAction

namespace TopComb

universe u v

variable {G : Type v} [Group G]

section Saturation

variable (H : Subgroup G) (X : Type u) [MulAction G X]

/-- The `G`-subspace `G X^H` of `X`: the points `x` such that some `g x` is fixed by `H`. -/
def fixedSaturation : SubMulAction G X where
  carrier := {x | ∃ g : G, g • x ∈ MulAction.fixedPoints H X}
  smul_mem' a x := fun ⟨g, hg⟩ => ⟨g * a⁻¹, by rwa [mul_smul, inv_smul_smul]⟩

variable {H X}

theorem mem_fixedSaturation {x : X} :
    x ∈ fixedSaturation H X ↔ ∃ g : G, g • x ∈ MulAction.fixedPoints H X :=
  Iff.rfl

theorem fixedPoints_subset_fixedSaturation {x : X} (hx : x ∈ MulAction.fixedPoints H X) :
    x ∈ fixedSaturation H X :=
  ⟨1, by rwa [one_smul]⟩

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TopologicalSpace X]
  [ContinuousSMul G X] [T2Space X]

/-- The action map `G × X^H → X` of a compact group is proper. -/
theorem isProperMap_smul_fixedPoints :
    IsProperMap fun p : G × MulAction.fixedPoints H X => p.1 • (p.2 : X) := by
  let e : G × X ≃ₜ G × X :=
    { toFun := fun p => (p.1, p.1 • p.2)
      invFun := fun p => (p.1, p.1⁻¹ • p.2)
      left_inv := fun p => Prod.ext rfl (inv_smul_smul _ _)
      right_inv := fun p => Prod.ext rfl (smul_inv_smul _ _)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have h1 : IsProperMap (fun p : G × X => p.1 • p.2) :=
    (isProperMap_snd_of_compactSpace (X := G) (Y := X)).comp e.isProperMap
  exact h1.comp ((Homeomorph.refl G).isProperMap.prodMap
    (isClosed_fixedPoints_of_subgroup (X := X) H).isClosedEmbedding_subtypeVal.isProperMap)

theorem isClosed_fixedSaturation : IsClosed (fixedSaturation H X : Set X) := by
  have : (fixedSaturation H X : Set X) =
      range fun p : G × MulAction.fixedPoints H X => p.1 • (p.2 : X) := by
    ext x
    constructor
    · rintro ⟨g, hg⟩
      exact ⟨(g⁻¹, ⟨g • x, hg⟩), inv_smul_smul g x⟩
    · rintro ⟨⟨g, x⟩, rfl⟩
      exact ⟨g⁻¹, by simp⟩
  rw [this]
  exact isProperMap_smul_fixedPoints.isClosedMap.isClosed_range

/-- **Extension from the fixed point set to its saturation.** A family of maps `f_t : X^H → Q` with
`f_t(g x) = g f_t(x)` whenever `x` and `g x` belong to `X^H` extends to a family of `G`-maps
`G X^H → Q`. -/
theorem exists_saturation_extension {Q : Type*} [TopologicalSpace Q] [MulAction G Q]
    [ContinuousSMul G Q] (f : C(I × MulAction.fixedPoints H X, Q))
    (hf : ∀ t (x x' : MulAction.fixedPoints H X) (g : G), g • (x : X) = x' →
      f (t, x') = g • f (t, x)) :
    ∃ F : C(I × fixedSaturation H X, Q), (∀ t (g : G) x, F (t, g • x) = g • F (t, x)) ∧
      ∀ t (x : MulAction.fixedPoints H X),
        F (t, ⟨x, fixedPoints_subset_fixedSaturation x.2⟩) = f (t, x) := by
  let a : I × G × MulAction.fixedPoints H X → I × fixedSaturation H X := fun p =>
    (p.1, ⟨p.2.1 • (p.2.2 : X), p.2.1⁻¹, by simp⟩)
  have ha : Continuous a := by fun_prop
  have has : Surjective a := by
    rintro ⟨t, x, g, hg⟩
    exact ⟨(t, g⁻¹, ⟨g • x, hg⟩), Prod.ext rfl (Subtype.ext (inv_smul_smul g x))⟩
  have hac : IsClosedMap a := by
    have h1 : IsClosedMap (Prod.map id fun p : G × MulAction.fixedPoints H X => p.1 • (p.2 : X) :
        I × G × MulAction.fixedPoints H X → I × X) :=
      ((Homeomorph.refl I).isProperMap.prodMap isProperMap_smul_fixedPoints).isClosedMap
    intro C hC
    have h2 := (h1 C hC).preimage (by fun_prop :
      Continuous fun p : I × fixedSaturation H X => (p.1, (p.2 : X)))
    convert h2 using 1
    ext ⟨t, x⟩
    constructor
    · rintro ⟨p, hp, hpx⟩
      exact ⟨p, hp, by rw [← hpx]; rfl⟩
    · rintro ⟨p, hp, hpx⟩
      have h3 : p.1 = t := congrArg Prod.fst hpx
      have h4 : p.2.1 • (p.2.2 : X) = x := congrArg Prod.snd hpx
      exact ⟨p, hp, Prod.ext h3 (Subtype.ext h4)⟩
  have hq := hac.isQuotientMap ha has
  let k : I × G × MulAction.fixedPoints H X → Q := fun p => p.2.1 • f (p.1, p.2.2)
  have hk : Continuous k := by fun_prop
  have hfac : ∀ p p', a p = a p' → k p = k p' := by
    rintro ⟨t, g, x⟩ ⟨t', g', x'⟩ h
    obtain rfl : t = t' := congrArg Prod.fst h
    have h2 : g • (x : X) = g' • (x' : X) := congrArg (fun p => (p.2 : X)) h
    change g • f (t, x) = g' • f (t, x')
    rw [hf t x x' (g'⁻¹ * g) (by rw [mul_smul, h2, inv_smul_smul]), smul_smul, mul_inv_cancel_left]
  let F : I × fixedSaturation H X → Q := fun p => k (surjInv has p)
  have hF : ∀ p, F (a p) = k p := fun p => hfac _ _ (surjInv_eq has _)
  have hFc : Continuous F := hq.continuous_iff.2 (hk.congr fun p => (hF p).symm)
  refine ⟨⟨F, hFc⟩, fun t g x => ?_, fun t x => ?_⟩
  · obtain ⟨⟨t', b, x⟩, hx⟩ := has (t, x)
    obtain rfl : t' = t := congrArg Prod.fst hx
    obtain rfl := congrArg Prod.snd hx
    change F (t', g • (a (t', b, x)).2) = g • F (a (t', b, x))
    rw [hF, show (t', g • (a (t', b, x)).2) = a (t', g * b, x) from
      Prod.ext rfl (Subtype.ext (mul_smul g b (x : X)).symm), hF]
    exact mul_smul g b _
  · refine Eq.trans ?_ ((hF (t, 1, x)).trans (one_smul G _))
    exact congrArg F (Prod.ext rfl (Subtype.ext (one_smul G (x : X)).symm))

end Saturation

section Extension

variable {Z : Type*} [TopologicalSpace Z] [MulAction G Z]

/-- An invariant subspace `D` of a `G`-space `Z` is a **`G`-neighbourhood retract** if there are an
open invariant set `U ⊇ D` and a `G`-map `U → D` which is the identity on `D`. -/
def IsGNeighborhoodRetract (D : SubMulAction G Z) : Prop :=
  ∃ (U : SubMulAction G Z) (hU : D ≤ U) (r : EquivariantMap G U D), IsOpen (U : Set Z) ∧
    ∀ x : D, r ⟨x, hU x.2⟩ = x

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [ContinuousSMul G Z]
  [T2Space Z] [ParacompactSpace Z] {B Q : Type*} [TopologicalSpace B] [MulAction G B]
  [TopologicalSpace Q] [MulAction G Q] [Nonempty Q]

/-- The invariant complement of an invariant subspace. -/
def complSub (D : SubMulAction G Z) : SubMulAction G Z where
  carrier := (D : Set Z)ᶜ
  smul_mem' g x hx h := hx (by simpa using D.smul_mem g⁻¹ h)

/-- **Extension from a neighbourhood retract.** Let `Q` have a contraction with parameters in `B`,
and let `D` be a closed `G`-neighbourhood retract in the paracompact `G`-space `Z` such that `Z ∖ D`
has a `G`-map to `B`. Then every `G`-map `D → Q` extends to a `G`-map `Z → Q`. -/
theorem exists_extension_of_neighborhoodRetract (Φ : ParametricContraction G B Q)
    {D : SubMulAction G Z} (hD : IsClosed (D : Set Z)) (hr : IsGNeighborhoodRetract D)
    (p : EquivariantMap G (complSub D) B) (f : EquivariantMap G D Q) :
    ∃ F : EquivariantMap G Z Q, ∀ x : D, F x = f x := by
  obtain ⟨U, hU, r, hUo, hrD⟩ := hr
  obtain ⟨u, huG, hu01, hu1, hu0⟩ := exists_invariant_urysohn (G := G) hD
    (fun g x hx => D.smul_mem g hx) hUo hU
  have hp (z : Z) (h : u z < 1) : z ∈ complSub D := fun hz => h.ne (hu1 z hz)
  have hrU (z : Z) (h : 0 < u z) : z ∈ U := by
    by_contra hz
    exact h.ne' (hu0 z hz)
  obtain ⟨F, hF⟩ := Φ.exists_extension u huG (fun z h => p ⟨z, hp z h⟩)
    (p.continuous.comp (continuous_subtype_val.subtype_mk fun z => hp z.1 z.2))
    (fun g z _ h => p.map_smul g ⟨z, hp z h⟩) (fun z h => f (r ⟨z, hrU z h⟩))
    (f.continuous.comp (r.continuous.comp (continuous_subtype_val.subtype_mk
      fun z => hrU z.1 z.2)))
    fun g z _ h => (congrArg f (r.map_smul g ⟨z, hrU z h⟩)).trans (f.map_smul g _)
  exact ⟨F, fun x => (hF x (hu1 x x.2)).trans (congrArg f (hrD x))⟩

end Extension

end TopComb
