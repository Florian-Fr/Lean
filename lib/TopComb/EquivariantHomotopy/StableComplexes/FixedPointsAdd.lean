module

public import TopComb.EquivariantHomotopy.StableSplitting.GeometricFixedPoints
public import TopComb.EquivariantHomotopy.StableStemSplitting.MapClasses

/-!
# The fixed point map of stable maps is additive

Let `φ : K → W` be a surjective homomorphism with kernel `H`. The fixed point map
`ω₀ᴷ(T; Y) → ω₀ᵂ(T^H; Y^H)` sends the class of `f` to the class of the restriction of `f` to the
fixed points of `H`. The addition of `ω₀ᴷ` is defined with a pinch of the sphere of a trivial
summand, and the restriction of this pinch to the fixed points is the pinch for `W`. Hence the fixed
point map is a homomorphism (`TopComb.StableClasses.fixedPointsHom`).
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint TauCeti

namespace TopComb

variable {K W : Type*} [Group K] [Group W] {φ : K →* W}

section Line

variable {U V : Type*}
  [NormedAddCommGroup U] [NormedSpace ℂ U] [FiniteDimensional ℂ U] [DistribMulAction W U]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] [DistribMulAction K V]

/-- The map `ℂ ⊕ U → ℂ ⊕ V`, `(z, u) ↦ (z, ι(u))`. -/
def fixedLine (ι : U →ₗ[ℂ] V) : (TrivialLine W × U) →ₗ[ℂ] (TrivialLine K × V) :=
  (LinearMap.id : ℂ →ₗ[ℂ] ℂ).prodMap ι

omit [FiniteDimensional ℂ U] [FiniteDimensional ℂ V] in
/-- The fixed vectors of `ℂ ⊕ V`. -/
theorem IsFixedRep.line {ι : U →ₗ[ℂ] V} (hι : IsFixedRep φ ι) :
    IsFixedRep φ (fixedLine (K := K) (W := W) ι) where
  injective := Function.injective_id.prodMap hι.injective
  map_smul k u := Prod.ext rfl (hι.map_smul k u.2)
  exists_eq v hv := by
    obtain ⟨u, hu⟩ := hι.exists_eq v.2 fun k hk ↦ congrArg Prod.snd (hv k hk)
    exact ⟨(v.1, u), Prod.ext rfl hu⟩

omit [FiniteDimensional ℂ U] [FiniteDimensional ℂ V] [Group K] [Group W] [DistribMulAction W U]
  [DistribMulAction K V] in
theorem map_fixedLine_elim (ι : U →ₗ[ℂ] V) (u : TrivialLine W × U) (r : OnePoint (Fin 1 → ℝ)) :
    OnePoint.map (fixedLine (K := K) ι) (r.elim ∞ fun r ↦
      ((((⟨r 0, Complex.im u.1⟩ : ℂ), u.2) : TrivialLine W × U) : OnePoint (TrivialLine W × U))) =
    r.elim ∞ fun r ↦ ((((⟨r 0, Complex.im u.1⟩ : ℂ), ι u.2) : TrivialLine K × V) :
      OnePoint (TrivialLine K × V)) := by
  cases r <;> rfl

/-- The first map of the pinch is compatible with the passage to fixed points. -/
theorem map_complexPinch_left (ι : U →ₗ[ℂ] V) (u : OnePoint (TrivialLine W × U)) :
    OnePoint.map (fixedLine (K := K) ι) ((complexPinch W U).left.1 u) =
      (complexPinch K V).left.1 (OnePoint.map (fixedLine ι) u) := by
  cases u with
  | infty =>
    exact (congrArg _ (complexPinch W U).left.2).trans (complexPinch K V).left.2.symm
  | coe u =>
    refine (congrArg _ (complexPinch_left_coe W U u.1 u.2)).trans
      (Eq.trans ?_ (complexPinch_left_coe K V u.1 (ι u.2)).symm)
    exact map_fixedLine_elim ι u _

/-- The second map of the pinch is compatible with the passage to fixed points. -/
theorem map_complexPinch_right (ι : U →ₗ[ℂ] V) (u : OnePoint (TrivialLine W × U)) :
    OnePoint.map (fixedLine (K := K) ι) ((complexPinch W U).right.1 u) =
      (complexPinch K V).right.1 (OnePoint.map (fixedLine ι) u) := by
  cases u with
  | infty =>
    exact (congrArg _ (complexPinch W U).right.2).trans (complexPinch K V).right.2.symm
  | coe u =>
    refine (congrArg _ (complexPinch_right_coe W U u.1 u.2)).trans
      (Eq.trans ?_ (complexPinch_right_coe K V u.1 (ι u.2)).symm)
    exact map_fixedLine_elim ι u _

variable {T₀ T Y₀ Y : Type*} [TopologicalSpace T₀] [MulAction W T₀] [TopologicalSpace T]
  [MulAction K T] [TopologicalSpace Y₀] [MulAction W Y₀] [TopologicalSpace Y] [MulAction K Y]
  {t₀' : T₀} {t₀ : T} {y₀' : Y₀} {y₀ : Y} {ht₀' : ∀ w : W, w • t₀' = t₀'}
  {ht₀ : ∀ k : K, k • t₀ = t₀} {hy₀' : ∀ w : W, w • y₀' = y₀'} {hy₀ : ∀ k : K, k • y₀ = y₀}

/-- The restriction of a sum of maps to the fixed points is the sum of the restrictions. -/
theorem IsFixedMap.pinchAdd {j : FixedModel φ t₀' t₀} {i : FixedModel φ y₀' y₀}
    {ι : U →ₗ[ℂ] V} {hι : IsFixedRep φ ι}
    {f g : PointedEquivariantMap K (RepSuspension K (TrivialLine K × V) ht₀)
      (RepSuspension K (TrivialLine K × V) hy₀) Smash.base Smash.base}
    {f₀ g₀ : PointedEquivariantMap W (RepSuspension W (TrivialLine W × U) ht₀')
      (RepSuspension W (TrivialLine W × U) hy₀') Smash.base Smash.base}
    (hf : IsFixedMap j i hι.line f f₀) (hg : IsFixedMap j i hι.line g g₀) :
    IsFixedMap j i hι.line
      (TopComb.pinchAdd (complexPinch K V) OnePoint.isClosed_infty Smash.smul_base f g)
      (TopComb.pinchAdd (complexPinch W U) OnePoint.isClosed_infty Smash.smul_base f₀ g₀) := by
  intro z
  induction z using Smash.mk_induction with
  | h u t =>
  rcases (complexPinch W U).disj u with h | h
  · have h' : (complexPinch K V).left.1 (OnePoint.map (fixedLine ι) u) = ∞ := by
      rw [← map_complexPinch_left, h]
      rfl
    refine (congrArg _ (pinchAdd_of_left (complexPinch W U) _ _ f₀ g₀ h t)).trans ?_
    refine Eq.trans ?_ (pinchAdd_of_left (complexPinch K V) _ _ f g h' (j.toMap t)).symm
    refine (hg _).trans (congrArg (fun v ↦ g.1 (Smash.mk v (j.toMap t))) ?_)
    exact map_complexPinch_right ι u
  · have h' : (complexPinch K V).right.1 (OnePoint.map (fixedLine ι) u) = ∞ := by
      rw [← map_complexPinch_right, h]
      rfl
    refine (congrArg _ (pinchAdd_of_right (complexPinch W U) _ _ f₀ g₀ h t)).trans ?_
    refine Eq.trans ?_ (pinchAdd_of_right (complexPinch K V) _ _ f g h' (j.toMap t)).symm
    refine (hf _).trans (congrArg (fun v ↦ f.1 (Smash.mk v (j.toMap t))) ?_)
    exact map_complexPinch_left ι u

end Line

namespace StableClasses

variable {T₀ T Y₀ Y : Type*} [TopologicalSpace T₀] [MulAction W T₀] [TopologicalSpace T]
  [MulAction K T] [TopologicalSpace Y₀] [MulAction W Y₀] [TopologicalSpace Y] [MulAction K Y]
  {t₀' : T₀} {t₀ : T} {y₀' : Y₀} {y₀ : Y} {ht₀' : ∀ w : W, w • t₀' = t₀'}
  {ht₀ : ∀ k : K, k • t₀ = t₀} {hy₀' : ∀ w : W, w • y₀' = y₀'} {hy₀ : ∀ k : K, k • y₀ = y₀}

/-- **The fixed point map is additive.** -/
theorem fixedPoints_add (hφ : Function.Surjective φ) (j : FixedModel φ t₀' t₀)
    (i : FixedModel φ y₀' y₀) (z w : StableClasses ht₀ hy₀) :
    fixedPoints ht₀' hy₀' hφ j i (z + w) =
      fixedPoints ht₀' hy₀' hφ j i z + fixedPoints ht₀' hy₀' hφ j i w := by
  obtain ⟨M, c, d, rfl, rfl⟩ := exists_common₂ z w
  rw [← stableClass_toLine c, ← stableClass_toLine d, ← stableClass_add]
  generalize toLine c = c
  generalize toLine d = d
  obtain ⟨N, ι, hι⟩ := exists_fixedRep hφ M.Space
  induction c using Quotient.inductionOn with
  | h f =>
  induction d using Quotient.inductionOn with
  | h g =>
  obtain ⟨f₀, hf⟩ := IsFixedMap.exists (hy₀' := hy₀') (ht₀' := ht₀') hφ j i hι.line f
  obtain ⟨g₀, hg⟩ := IsFixedMap.exists (hy₀' := hy₀') (ht₀' := ht₀') hφ j i hι.line g
  refine (fixedPoints_stableClass hφ (hι := hι.line) (hf.pinchAdd (hι := hι) hg)).trans ?_
  refine (stableClass_add (.mk f₀) (.mk g₀)).trans ?_
  exact congrArg₂ (· + ·) (fixedPoints_stableClass hφ hf).symm
    (fixedPoints_stableClass hφ hg).symm

variable (ht₀' hy₀') in
/-- **The fixed point homomorphism** `ω₀ᴷ(T; Y) → ω₀ᵂ(T^H; Y^H)`, for `W = K/H`. -/
def fixedPointsHom (hφ : Function.Surjective φ) (j : FixedModel φ t₀' t₀)
    (i : FixedModel φ y₀' y₀) : StableClasses ht₀ hy₀ →+ StableClasses ht₀' hy₀' :=
  AddMonoidHom.mk' (fixedPoints ht₀' hy₀' hφ j i) (fixedPoints_add hφ j i)

/-- The fixed point map sends the class of a map to the class of its restriction. -/
theorem fixedPoints_classOfMap (hφ : Function.Surjective φ) (j : FixedModel φ t₀' t₀)
    (i : FixedModel φ y₀' y₀) (f : PointedEquivariantMap K T Y t₀ y₀)
    (f₀ : PointedEquivariantMap W T₀ Y₀ t₀' y₀') (h : ∀ t, i.toMap (f₀.1 t) = f.1 (j.toMap t)) :
    fixedPoints ht₀' hy₀' hφ j i (classOfMap ht₀ hy₀ f) = classOfMap ht₀' hy₀' f₀ := by
  have hι : IsFixedRep (U := TrivialLine W) (V := TrivialLine K) φ (LinearMap.id : ℂ →ₗ[ℂ] ℂ) :=
    ⟨Function.injective_id, fun _ _ ↦ rfl, fun v _ ↦ ⟨v, rfl⟩⟩
  rw [← stableClass_mk_repSmashMap (V := TrivialLine K),
    ← stableClass_mk_repSmashMap (V := TrivialLine W)]
  refine fixedPoints_stableClass hφ (hι := hι) fun z ↦ ?_
  induction z using Smash.mk_induction with
  | h u t =>
    exact congrArg (fun y ↦ (Smash.mk (OnePoint.map (LinearMap.id : ℂ →ₗ[ℂ] ℂ) u :
      OnePoint (TrivialLine K)) y : RepSuspension K (TrivialLine K) hy₀)) (h t)

end StableClasses

end TopComb
