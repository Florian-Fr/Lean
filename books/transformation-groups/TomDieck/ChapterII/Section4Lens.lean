module

public import TopComb.LensSpace.HomotopyClassification

/-!
# Chapter II, Section 4: homotopy equivalences of lens spaces

T. tom Dieck, *Transformation Groups*, Section II.4, pp. 127–128: Propositions (4.12) and (4.13).

Let `G = ℤ/m` be a cyclic group of order `m ≥ 1`, and let `r₁, …, rₙ`, `n ≥ 1`, be positive integers
prime to `m`. The representation `V(r₁, …, rₙ)` is `ℂⁿ` with the action
`(a, (zᵢ)) ↦ (ζ^{rᵢ a} zᵢ)`, `ζ = exp(2πi/m)`. Its unit sphere `S(r₁, …, rₙ)` is
`TomDieck.RepresentationSphere m r hr`, and the lens space `L(r₁, …, rₙ) = S(r₁, …, rₙ)/G` is
`TomDieck.Lens m r hr`.

* We write `n = k + 1`, and `G` multiplicatively as `Multiplicative (ZMod m)`.
* That the `rᵢ` are positive is not needed: the action depends only on the classes of the `rᵢ` in
  `ℤ/m`, which are units (`weights`).
* All the spheres are the unit sphere of `ℂⁿ`, with the same orientation. The degree
  `TopComb.LensSphere.degree` of a map `S(r) → S(s)` is the degree in reduced integral homology,
  `ContinuousMap.sphereDegree`; it is the same for both orientations of `ℂⁿ`, if one takes the same
  one on both sides. For `n ≥ 2` it is the degree of the equivariant Hopf theorem (4.11)
  (`degree_eq_mapDegree`).
* For `n ≥ 2` the proofs use (4.11). For `n = 1` the spheres are circles, and `G`-maps of circles
  are classified directly, by lifting to the universal covering `ℝ → S¹`.
-/

@[expose] public section

noncomputable section

open Metric Module TauCeti TopComb
open scoped ContinuousMap

namespace TomDieck

variable {m k : ℕ}

/-- The classes in `(ℤ/m)ˣ` of integers `r₁, …, rₙ` prime to `m`. -/
def weights (r : Fin (k + 1) → ℕ) (hr : ∀ i, (r i).Coprime m) (i : Fin (k + 1)) : (ZMod m)ˣ :=
  ZMod.unitOfCoprime (r i) (hr i)

theorem coe_weights (r : Fin (k + 1) → ℕ) (hr : ∀ i, (r i).Coprime m) (i : Fin (k + 1)) :
    (weights r hr i : ZMod m) = r i := ZMod.coe_unitOfCoprime _ _

variable (m) in
/-- The unit sphere `S(r₁, …, rₙ)` of the representation `V(r₁, …, rₙ)` of `ℤ/m` (p. 127). -/
abbrev RepresentationSphere (r : Fin (k + 1) → ℕ) (hr : ∀ i, (r i).Coprime m) : Type :=
  LensSphere m (weights r hr)

variable (m) in
/-- The lens space `L(r₁, …, rₙ) = S(r₁, …, rₙ)/G` (p. 128). -/
abbrev Lens [NeZero m] (r : Fin (k + 1) → ℕ) (hr : ∀ i, (r i).Coprime m) : Type :=
  LensSpace m (weights r hr)

variable [NeZero m] {r s : Fin (k + 1) → ℕ} {hr : ∀ i, (r i).Coprime m}
  {hs : ∀ i, (s i).Coprime m}

local notation "Γ" => Multiplicative (ZMod m)

/-- **The action of `G = ℤ/m` on `S(r₁, …, rₙ)`** (p. 127): the class of the integer `a` multiplies
the `i`-th coordinate by `ζ^{rᵢ a}`, where `ζ = exp(2πi/m)`. -/
theorem action_II_4_12 (a : ℤ) (x : RepresentationSphere m r hr) (i : Fin (k + 1)) :
    (Multiplicative.ofAdd (a : ZMod m) • x).coord i =
      Complex.exp (2 * Real.pi * Complex.I / m) ^ (r i * a : ℤ) * x.coord i := by
  rw [LensSphere.coord_smul, coe_weights, toAdd_ofAdd, ← Complex.exp_int_mul]
  congr 1
  have h : ((r i : ZMod m) * (a : ZMod m)) = ((r i * a : ℤ) : ZMod m) := by push_cast; rfl
  rw [h, ZMod.toCircle_intCast]
  congr 1
  push_cast
  ring

/-- The points of the lens space `L(r₁, …, rₙ)` are the orbits of `S(r₁, …, rₙ)`, and the lens space
carries the quotient topology (p. 128). -/
theorem lens_II_4_13 (r : Fin (k + 1) → ℕ) (hr : ∀ i, (r i).Coprime m) :
    IsOpenQuotientMap (LensSphere.proj (weights r hr)) ∧
      ∀ x y : RepresentationSphere m r hr,
        LensSphere.proj (weights r hr) x = LensSphere.proj (weights r hr) y ↔ ∃ a : Γ, a • y = x :=
  ⟨LensSphere.isOpenQuotientMap_proj, fun _ _ ↦ LensSphere.proj_eq_iff⟩

omit [NeZero m] in
/-- **Comparison of degrees.** For `n = k + 1 ≥ 2` the degree of a map `S(r) → S(s)` is the degree
of the equivariant Hopf theorem (4.11), for any generator of the cohomology group
`H²ⁿ⁻¹(S(ℂⁿ); ℤ)`, used for both spheres. -/
theorem degree_eq_mapDegree {j : ℕ} {r s : Fin (j + 1 + 1) → ℕ} {hr : ∀ i, (r i).Coprime m}
    {hs : ∀ i, (s i).Coprime m}
    (o : CohomologyOrientation (sphere (0 : EuclideanSpace ℂ (Fin (j + 1 + 1))) 1) (2 * j + 1 + 2))
    (f : C(RepresentationSphere m r hr, RepresentationSphere m s hs)) :
    mapDegree (U := RepresentationSphere m r hr) (V := RepresentationSphere m s hs) o o f =
      LensSphere.degree f :=
  mapDegree_eq_sphereDegree (LensSphere.finrank_eq j) o f

/-- **Homotopy equivalences and degrees** (p. 127). For a `G`-map `f : S(r₁, …, rₙ) → S(s₁, …, sₙ)`
the following are equivalent: `f` is a `G`-homotopy equivalence; `f` is a homotopy equivalence; `f`
has degree `±1`. -/
theorem equivalences_II_4_12
    (f : GMap Γ (RepresentationSphere m r hr) (RepresentationSphere m s hs)) :
    List.TFAE [
      ∃ g : GMap Γ (RepresentationSphere m s hs) (RepresentationSphere m r hr),
        IsGHomotopic Γ (g.1.comp f.1) (ContinuousMap.id _) ∧
          IsGHomotopic Γ (f.1.comp g.1) (ContinuousMap.id _),
      ∃ g : C(RepresentationSphere m s hs, RepresentationSphere m r hr),
        (g.comp f.1).Homotopic (ContinuousMap.id _) ∧ (f.1.comp g).Homotopic (ContinuousMap.id _),
      LensSphere.degree f.1 = 1 ∨ LensSphere.degree f.1 = -1] := by
  tfae_have 1 ↔ 3 := LensSphere.exists_gHomotopyInverse_iff f
  tfae_have 2 ↔ 3 := LensSphere.exists_homotopyInverse_iff f
  tfae_finish

/-- **The degree modulo `m`** (p. 127). There are `G`-maps `S(r₁, …, rₙ) → S(s₁, …, sₙ)`, and their
degrees form exactly one congruence class modulo `m`. -/
theorem degrees_II_4_12 (r s : Fin (k + 1) → ℕ) (hr : ∀ i, (r i).Coprime m)
    (hs : ∀ i, (s i).Coprime m) :
    ∃ f : GMap Γ (RepresentationSphere m r hr) (RepresentationSphere m s hs), ∀ d : ℤ,
      (∃ g : GMap Γ (RepresentationSphere m r hr) (RepresentationSphere m s hs),
        LensSphere.degree g.1 = d) ↔ d ≡ LensSphere.degree f.1 [ZMOD m] := by
  obtain ⟨f⟩ := LensSphere.nonempty_gMap (weights r hr) (weights s hs)
  refine ⟨f, fun d ↦ ⟨?_, fun hd ↦ LensSphere.exists_degree_eq ?_⟩⟩
  · rintro ⟨g, rfl⟩
    exact LensSphere.degree_modEq g f
  · rw [(ZMod.intCast_eq_intCast_iff _ _ _).2 hd]
    exact LensSphere.degree_mul_prod f

/-- **`G`-homotopy classes and degrees** (p. 127, from (4.11)). Two `G`-maps
`S(r₁, …, rₙ) → S(s₁, …, sₙ)` are `G`-homotopic if and only if they have the same degree. -/
theorem homotopy_II_4_12
    (f g : GMap Γ (RepresentationSphere m r hr) (RepresentationSphere m s hs)) :
    IsGHomotopic Γ f.1 g.1 ↔ LensSphere.degree f.1 = LensSphere.degree g.1 :=
  LensSphere.isGHomotopic_iff f g

/-- **Proposition II(4.12).** For a `G`-map `f : S(r₁, …, rₙ) → S(s₁, …, sₙ)` we have
`d(f) r₁ ⋯ rₙ ≡ s₁ ⋯ sₙ mod m`. -/
theorem proposition_II_4_12
    (f : GMap Γ (RepresentationSphere m r hr) (RepresentationSphere m s hs)) :
    LensSphere.degree f.1 * ∏ i, (r i : ℤ) ≡ ∏ i, (s i : ℤ) [ZMOD m] := by
  rw [← ZMod.intCast_eq_intCast_iff]
  simpa [coe_weights] using LensSphere.degree_mul_prod f

/-- **Proposition II(4.12), second statement.** The spheres `S(r₁, …, rₙ)` and `S(s₁, …, sₙ)` are
oriented `G`-homotopy equivalent, that is, there is a `G`-homotopy equivalence of degree `1` between
them, if and only if `r₁ ⋯ rₙ ≡ s₁ ⋯ sₙ mod m`. -/
theorem proposition_II_4_12_equivalence (r s : Fin (k + 1) → ℕ) (hr : ∀ i, (r i).Coprime m)
    (hs : ∀ i, (s i).Coprime m) :
    (∃ f : GMap Γ (RepresentationSphere m r hr) (RepresentationSphere m s hs),
      LensSphere.degree f.1 = 1 ∧
        ∃ g : GMap Γ (RepresentationSphere m s hs) (RepresentationSphere m r hr),
          IsGHomotopic Γ (g.1.comp f.1) (ContinuousMap.id _) ∧
            IsGHomotopic Γ (f.1.comp g.1) (ContinuousMap.id _)) ↔
      ∏ i, r i ≡ ∏ i, s i [MOD m] := by
  rw [LensSphere.exists_degree_one_equivalence_iff, ← ZMod.natCast_eq_natCast_iff]
  simp [coe_weights]

/-- **Lifts of homotopy equivalences** (p. 128). For `n = k + 1 ≥ 2` a homotopy equivalence
`h : L(r₁, …, rₙ) → L(s₁, …, sₙ)` lifts to a map `H : S(r₁, …, rₙ) → S(s₁, …, sₙ)`, and there is an
automorphism `α` of `G` with `H(gx) = α(g) H(x)`. -/
theorem lift_II_4_13 (hk : 1 ≤ k) (h : Lens m r hr ≃ₕ Lens m s hs) :
    ∃ (H : C(RepresentationSphere m r hr, RepresentationSphere m s hs)) (α : Γ ≃* Γ),
      (∀ x, LensSphere.proj _ (H x) = h.toFun (LensSphere.proj _ x)) ∧
        ∀ (g : Γ) x, H (g • x) = α g • H x := by
  obtain ⟨u, f, -, hf⟩ := LensSphere.exists_gMap_of_homotopyEquiv hk h
  let e := LensSphere.rescale (weights s hs) u
  refine ⟨(e : C(_, _)).comp f.1,
    AddEquiv.toMultiplicative (DistribMulAction.toAddEquiv (ZMod m) u), hf, fun g x ↦ ?_⟩
  exact (congrArg _ (f.2 g x)).trans (LensSphere.rescale_smul u g (f.1 x))

/-- **Proposition II(4.13).** The lens spaces `L(r₁, …, rₙ)` and `L(s₁, …, sₙ)` are homotopy
equivalent if and only if there is a unit `u` of `ℤ/m` with `r₁ ⋯ rₙ ≡ ± uⁿ s₁ ⋯ sₙ mod m`, here
with `n = k + 1`. -/
theorem proposition_II_4_13 (r s : Fin (k + 1) → ℕ) (hr : ∀ i, (r i).Coprime m)
    (hs : ∀ i, (s i).Coprime m) :
    Nonempty (Lens m r hr ≃ₕ Lens m s hs) ↔ ∃ u : (ZMod m)ˣ,
      ((∏ i, r i : ℕ) : ZMod m) = (u : ZMod m) ^ (k + 1) * (∏ i, s i : ℕ) ∨
        ((∏ i, r i : ℕ) : ZMod m) = -((u : ZMod m) ^ (k + 1) * (∏ i, s i : ℕ)) := by
  rw [lensSpace_homotopyEquiv_iff]
  simp [coe_weights]

end TomDieck
