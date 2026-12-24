module

public import TomDieck.ChapterII.Section5Congruences
public import TopComb.KTheory.EquivariantMapDegrees.PointedCharacters

/-!
# tom Dieck, Chapter II, Section 5: the K-theory degree of a pointed map

T. tom Dieck, *Transformation Groups*, de Gruyter Studies in Mathematics 8, 1987, p. 134: the
K-theory degree `a(f) ∈ R(G)` of a pointed `G`-map `f : S^V → S^W`, the diagram (5.2) and the
equation (5.3). The group `G` is finite, and `V` and `W` are unitary representations `ρ` and `σ`.
The pointed maps are the maps `f` with `IsOnePointEquivariant ρ σ f` and `f ∞ = ∞`.

* `degree_II_5_K`: there is a unique `a(f)` with `f^* b(W) = a(f) b(V)`.
* `degree_II_5_K_radial`, `degree_II_5_K_suspension`: for the radial extension of a map
  `S(V) → S(W)` it is the element in `display_II_5_3`; it does not change if `f` is replaced by the
  radial map `V ⊕ ℂ → W ⊕ ℂ` which defines the degree `d(f)`.
* `degree_II_5_K_id`, `degree_II_5_K_comp`, `degree_II_5_K_homotopic`, `degree_II_5_K_smash`,
  `degree_II_5_K_res`, `degree_II_5_K_euler`: identity maps, compositions, homotopies, smash
  products, restriction to subgroups, and maps with `f(0) = 0`.
* `display_II_5_2`: the diagram (5.2) and the values of its maps on the Bott classes, for each
  subgroup `C` of `G`; `λ(V_C)` is the element `λ₋₁(V_C)` of `R(C)` for the orthogonal complement
  `V_C` of `V^C`.
* `proposition_II_5_6_ring`: Proposition (5.6) in `R(C)`, for each subgroup `C` of `G`.
* `display_II_5_3_restriction`: the equation `λ(W_C) d(f^C) = a_C(f) λ(V_C)` in `R(C)`.
* `display_II_5_3_pointed`: the equation (5.3) for the characters.
* `proposition_II_5_6_lambda`: the character of `λ(V_C)` at a generator of `C`.
-/

@[expose] public section

noncomputable section

open Module TauCeti TopComb TopComb.ExteriorCharacters TopComb.UnitaryRep TopComb.BurnsideRing
open TopComb.EquivariantThom TopComb.EquivariantStable
open scoped OnePoint

namespace TomDieck

variable {G V W : Type} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : G →* (V ≃ₗᵢ[ℂ] V)} {σ : G →* (W ≃ₗᵢ[ℂ] W)} {f : C(OnePoint V, OnePoint W)}

/-! ### The K-theory degree -/

section Degree

variable [Finite G]

/-- **The K-theory degree of a pointed `G`-map** `f : S^V → S^W`, p. 134: there is a unique element
`a(f) ∈ R(G)` with `f^* b(W) = a(f) b(V)`. -/
theorem degree_II_5_K (hf : IsOnePointEquivariant ρ σ f) (h : f ∞ = ∞) :
    ∃! a : repRing ℂ G, pullContinuousK (onePointEquivariantHom hf)
      (continuous_onePointEquivariantHom hf) (repBottK G (RepSpace σ)) =
        a • repBottK G (RepSpace ρ) :=
  ⟨onePointCoefficient hf h, pull_onePointCoefficient hf h, fun _ hr ↦
    (pointedBottCoefficient_eq hr).symm⟩

/-- **Radial extensions**: for the radial extension of a `G`-map `S(V) → S(W)` the element `a(f)` is
the element of `display_II_5_3`. -/
theorem degree_II_5_K_radial (F : RadialMap V W) (hF : ∀ g v, F (ρ g v) = σ g (F v))
    (hf : IsOnePointEquivariant ρ σ ⟨OnePoint.map F, continuous_onePointMap F⟩) :
    onePointCoefficient hf rfl = bottCoefficient ρ σ F hF :=
  (pointedBottCoefficient_congr fun _ ↦ rfl).trans (pointedBottCoefficient_onePointHom ρ σ F hF)

/-- The K-theory degree of `f` is the K-theory degree of the radial map `V ⊕ ℂ → W ⊕ ℂ` given by the
suspension of `f`. -/
theorem degree_II_5_K_suspension (hf : IsOnePointEquivariant ρ σ f) (h : f ∞ = ∞) :
    onePointCoefficient hf h =
      bottCoefficient (addTrivial ρ) (addTrivial σ) (suspMap f) (suspMap_addTrivial hf) :=
  (bottCoefficient_suspMap hf h).symm

/-- The K-theory degree of the identity is `1`. -/
theorem degree_II_5_K_id (hf : IsOnePointEquivariant ρ ρ (.id (OnePoint V))) :
    onePointCoefficient hf rfl = 1 :=
  (pointedBottCoefficient_congr fun _ ↦ rfl).trans pointedBottCoefficient_id

/-- **Compositions**: `a(k f) = a(k) a(f)`. -/
theorem degree_II_5_K_comp {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [FiniteDimensional ℂ X] {τ : G →* (X ≃ₗᵢ[ℂ] X)} (hf : IsOnePointEquivariant ρ σ f)
    (h : f ∞ = ∞) {k : C(OnePoint W, OnePoint X)} (hk : IsOnePointEquivariant σ τ k)
    (h' : k ∞ = ∞) (hc : IsOnePointEquivariant ρ τ (k.comp f)) (h'' : k.comp f ∞ = ∞) :
    onePointCoefficient hc h'' = onePointCoefficient hk h' * onePointCoefficient hf h :=
  onePointCoefficient_comp hf h hk h' hc h''

/-- **Homotopy invariance**: `a(f)` depends only on the `G`-homotopy class of `f`. -/
theorem degree_II_5_K_homotopic (F : unitInterval → C(OnePoint V, OnePoint W))
    (hc : Continuous fun p : unitInterval × OnePoint V ↦ F p.1 p.2)
    (hF : ∀ t, IsOnePointEquivariant ρ σ (F t)) (h0 : F 0 ∞ = ∞) (h1 : F 1 ∞ = ∞) :
    onePointCoefficient (hF 0) h0 = onePointCoefficient (hF 1) h1 :=
  pointedBottCoefficient_homotopic (V := RepSpace ρ) (W := RepSpace σ)
    (fun t ↦ onePointEquivariantHom (hF t)) hc h0 h1

/-- **Smash products**: `a(f ∧ k) = a(f) a(k)` for pointed `G`-maps `f : S^V → S^W` and
`k : S^{V'} → S^{W'}`. The map `f ∧ k : S^{V ⊕ V'} → S^{W ⊕ W'}` sends `(v, v')` to
`f(v) ∧ k(v')`. -/
theorem degree_II_5_K_smash {V' W' : Type} [NormedAddCommGroup V'] [InnerProductSpace ℂ V']
    [FiniteDimensional ℂ V'] [NormedAddCommGroup W'] [InnerProductSpace ℂ W']
    [FiniteDimensional ℂ W'] {ρ' : G →* (V' ≃ₗᵢ[ℂ] V')} {σ' : G →* (W' ≃ₗᵢ[ℂ] W')}
    (hf : IsOnePointEquivariant ρ σ f) (h : f ∞ = ∞) {k : C(OnePoint V', OnePoint W')}
    (hk : IsOnePointEquivariant ρ' σ' k) (h' : k ∞ = ∞)
    {l : C(OnePoint (WithLp 2 (V × V')), OnePoint (WithLp 2 (W × W')))}
    (hl : IsOnePointEquivariant (sumRep ρ ρ') (sumRep σ σ') l) (h'' : l ∞ = ∞)
    (hs : ∀ (v : V) (v' : V'), l (WithLp.toLp 2 (v, v') : WithLp 2 (V × V')) =
      sphereAdd ((WithLp.linearEquiv 2 ℂ (W × W')).symm.restrictScalars ℝ) (f v, k v')) :
    onePointCoefficient hl h'' = onePointCoefficient hf h * onePointCoefficient hk h' := by
  let φ : (RepSpace ρ × RepSpace ρ') ≃ₗ[ℂ] RepSpace (sumRep ρ ρ') :=
    (WithLp.linearEquiv 2 ℂ (V × V')).symm
  let ψ : (RepSpace σ × RepSpace σ') ≃ₗ[ℂ] RepSpace (sumRep σ σ') :=
    (WithLp.linearEquiv 2 ℂ (W × W')).symm
  refine pointedBottCoefficient_of_smash φ (fun _ _ ↦ rfl) ψ (fun _ _ ↦ rfl) fun p ↦ ?_
  obtain ⟨p, q⟩ := p
  let β : OnePoint W × OnePoint W' → OnePoint (WithLp 2 (W × W')) :=
    sphereAdd ((WithLp.linearEquiv 2 ℂ (W × W')).symm.restrictScalars ℝ)
  cases p with
  | infty => exact h''.trans (congrArg (fun z ↦ β (z, k q)) h).symm
  | coe v =>
    cases q with
    | infty =>
      exact h''.trans ((congrArg (fun z ↦ β (f (OnePoint.some (X := V) v), z)) h').trans
        (sphereAdd_infty_right _ _)).symm
    | coe v' => exact hs v v'

/-- **Restriction**, p. 134: the K-theory degree of `f` as a map of representations of a subgroup
`C` is the restriction `a_C(f)` of `a(f)`. -/
theorem degree_II_5_K_res (hf : IsOnePointEquivariant ρ σ f) (h : f ∞ = ∞) (C : Subgroup G) :
    onePointCoefficient (ρ := ρ.comp C.subtype) (σ := σ.comp C.subtype) (f := f)
      (fun a ↦ hf a) h = repRingRes ℂ C.subtype (onePointCoefficient hf h) :=
  onePointCoefficient_res C.subtype hf h

/-- **Euler classes**: if `f(0) = 0`, then `a(f) λ₋₁(V) = λ₋₁(W)`. -/
theorem degree_II_5_K_euler (hf : IsOnePointEquivariant ρ σ f) (h : f ∞ = ∞)
    (h0 : f (0 : V) = (0 : W)) : onePointCoefficient hf h * lambda (repObj G (RepSpace ρ)) =
      lambda (repObj G (RepSpace σ)) :=
  onePointCoefficient_mul_lambda hf h h0

/-! ### The diagram (5.2) -/

/-- **The diagram II (5.2)** for a pointed `G`-map `f : S^V → S^W` and a subgroup `C` of `G`. The
square with the maps `f^* : K_C(S^W) → K_C(S^V)` and `(f^C)^* : K_C(S^{W^C}) → K_C(S^{V^C})` and the
restrictions `i_W^*` and `i_V^*` to the fixed points commutes. The values on the Bott classes are
`i_V^* b(V) = λ(V_C) b(V^C)`, `i_W^* b(W) = λ(W_C) b(W^C)`, `f^* b(W) = a_C(f) b(V)` and
`(f^C)^* b(W^C) = d(f^C) b(V^C)`. Here `V_C` is the orthogonal complement of `V^C`, and
`λ(V_C) = λ₋₁(V_C) ∈ R(C)`. In the book `C` is a cyclic group. -/
theorem display_II_5_2 (hf : IsOnePointEquivariant ρ σ f) (h : f ∞ = ∞)
    (C : Subgroup G) :
    let hC : IsOnePointEquivariant (ρ.comp C.subtype) (σ.comp C.subtype) f := fun a ↦ hf a
    let hfix := isOnePointEquivariant_fixed C hf
    (∀ x : ContinuousK C (OnePoint (RepSpace (σ.comp C.subtype))),
      pullContinuousK (onePointInclHom ρ C) (continuous_onePointInclHom ρ C)
        (pullContinuousK (onePointEquivariantHom hC) (continuous_onePointEquivariantHom hC) x) =
      pullContinuousK (onePointEquivariantHom hfix) (continuous_onePointEquivariantHom hfix)
        (pullContinuousK (onePointInclHom σ C) (continuous_onePointInclHom σ C) x)) ∧
    pullContinuousK (onePointInclHom ρ C) (continuous_onePointInclHom ρ C)
        (repBottK C (RepSpace (ρ.comp C.subtype))) =
      lambda (repObj C (RepSpace (complementRep ρ C))) •
        repBottK C (RepSpace (1 : C →* (fixed ρ C ≃ₗᵢ[ℂ] fixed ρ C))) ∧
    pullContinuousK (onePointInclHom σ C) (continuous_onePointInclHom σ C)
        (repBottK C (RepSpace (σ.comp C.subtype))) =
      lambda (repObj C (RepSpace (complementRep σ C))) •
        repBottK C (RepSpace (1 : C →* (fixed σ C ≃ₗᵢ[ℂ] fixed σ C))) ∧
    pullContinuousK (onePointEquivariantHom hC) (continuous_onePointEquivariantHom hC)
        (repBottK C (RepSpace (σ.comp C.subtype))) =
      repRingRes ℂ C.subtype (onePointCoefficient hf h) •
        repBottK C (RepSpace (ρ.comp C.subtype)) ∧
    pullContinuousK (onePointEquivariantHom hfix) (continuous_onePointEquivariantHom hfix)
        (repBottK C (RepSpace (1 : C →* (fixed σ C ≃ₗᵢ[ℂ] fixed σ C)))) =
      (onePointDegree (fixedOnePointMap hf C) : repRing ℂ C) •
        repBottK C (RepSpace (1 : C →* (fixed ρ C ≃ₗᵢ[ℂ] fixed ρ C))) := by
  intro hC hfix
  refine ⟨fun x ↦ pull_square (f := onePointInclHom ρ C) (g := onePointEquivariantHom hC)
      (f' := onePointEquivariantHom hfix) (g' := onePointInclHom σ C)
      (fun p ↦ (onePointIncl_fixedOnePointMap hf C p).symm) x,
    pull_onePointIncl_repBottK ρ C, pull_onePointIncl_repBottK σ C, ?_, ?_⟩
  · rw [← onePointCoefficient_res C.subtype hf h]
    exact pull_onePointCoefficient hC h
  · have h1 := pull_onePointCoefficient hfix (fixedOnePointMap_infty C hf h)
    rwa [onePointCoefficient_of_trivial (fun _ ↦ rfl) (fun _ ↦ rfl)] at h1

/-- **Proposition II (5.6)** for each subgroup `C` of `G`: there is a unique `l ∈ R(C)` with
`i^* b(V) = l b(V^C)`, where `i : S^{V^C} → S^V` is the inclusion, and `l` is the alternating sum
`λ₋₁(V_C)` of the exterior powers of the orthogonal complement `V_C` of `V^C`. -/
theorem proposition_II_5_6_ring (ρ : G →* (V ≃ₗᵢ[ℂ] V)) (C : Subgroup G) :
    ∃! l : repRing ℂ C,
      pullContinuousK (onePointInclHom ρ C) (continuous_onePointInclHom ρ C)
          (repBottK C (RepSpace (ρ.comp C.subtype))) =
        l • repBottK C (RepSpace (1 : C →* (fixed ρ C ≃ₗᵢ[ℂ] fixed ρ C))) ∧
      l = ∑ i ∈ Finset.range (finrank ℂ ((fixed ρ C)ᗮ : Submodule ℂ V) + 1),
        (-1) ^ i * SplitK0.of (power (repObj C (RepSpace (complementRep ρ C))) i) := by
  have h := pull_onePointIncl_repBottK ρ C
  exact ⟨_, ⟨h, lambda_eq _⟩, fun r hr ↦ smul_repBottK_injective (hr.1.symm.trans h)⟩

/-- **The equation before II (5.3)**, p. 134: `λ(W_C) d(f^C) = a_C(f) λ(V_C)` in `R(C)`, for a
pointed `G`-map `f : S^V → S^W` and each subgroup `C` of `G`. -/
theorem display_II_5_3_restriction (hf : IsOnePointEquivariant ρ σ f) (h : f ∞ = ∞)
    (C : Subgroup G) :
    lambda (repObj C (RepSpace (complementRep σ C))) * onePointDegree (fixedOnePointMap hf C) =
      repRingRes ℂ C.subtype (onePointCoefficient hf h) *
        lambda (repObj C (RepSpace (complementRep ρ C))) :=
  (mul_comm _ _).trans (res_onePointCoefficient_mul_lambda C hf h).symm

end Degree

/-! ### The equation (5.3) -/

section Characters

variable [Fintype G] [TopologicalSpace G] [DiscreteTopology G]

/-- **Display II (5.3)** for pointed `G`-maps `f : S^V → S^W`. There is a unique `a(f) ∈ R(G)` with
`f^* b(W) = a(f) b(V)`, and `λ₋₁(W_C)(g) d(f^C) = a(f)(g) λ₋₁(V_C)(g)` for each `g ∈ G`, where `C`
is the group generated by `g`. -/
theorem display_II_5_3_pointed (hf : IsOnePointEquivariant ρ σ f) (h : f ∞ = ∞) :
    ∃! a : repRing ℂ G,
      pullContinuousK (onePointEquivariantHom hf) (continuous_onePointEquivariantHom hf)
        (repBottK G (RepSpace σ)) = a • repBottK G (RepSpace ρ) ∧
      ∀ g, value (contRep σ) g * onePointDegree (fixedOnePointMap hf (Subgroup.zpowers g)) =
        repRingCharacter ℂ G a g * value (contRep ρ) g :=
  ⟨onePointCoefficient hf h, ⟨pull_onePointCoefficient hf h,
    onePointCoefficient_degreeEquation hf h⟩, fun _ hr ↦ (pointedBottCoefficient_eq hr.1).symm⟩

/-- **Display II (5.7)** for the K-theory degree: `a(f)(g) = λ₋₁(W_C - V_C)(g) d(f^C)`. -/
theorem display_II_5_7_pointed (hf : IsOnePointEquivariant ρ σ f) (h : f ∞ = ∞) (g : G) :
    repRingCharacter ℂ G (onePointCoefficient hf h) g = ratio (contRep σ) (contRep ρ) g *
      onePointDegree (fixedOnePointMap hf (Subgroup.zpowers g)) :=
  (onePointCoefficient_degreeEquation hf h).formula g

/-- **Proposition II (5.6)** for the element `λ(V_C) = λ₋₁(V_C)` of `R(C)`, where `C` is the group
generated by `g`: its character has the value `λ₋₁(V_C)(g)` at `g`. -/
theorem proposition_II_5_6_lambda (ρ : G →* (V ≃ₗᵢ[ℂ] V)) (g : G) :
    repRingCharacter ℂ _ (lambda (repObj (Subgroup.zpowers g)
      (RepSpace (complementRep ρ (Subgroup.zpowers g))))) ⟨g, Subgroup.mem_zpowers g⟩ =
        value (contRep ρ) g :=
  character_lambda_complementRep ρ g

end Characters

end TomDieck
