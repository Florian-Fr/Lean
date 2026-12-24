module

public import TopComb.TransformationGroups.SigmaSpaceAdjunction
public import TauCeti.LowDimTopology.Heegaard.LensSpace.Embedding

/-!
# Lens spaces as two solid tori glued along a linear map of the torus

The three-dimensional lens space `L(k, 1)` (`TauCeti.LensSpace k ![1, 1]`, the orbit space of
`S³ ⊆ ℂ²` under `z ↦ ζ z`, `ζ^k = 1`) is the union of two solid tori glued along their boundary
tori. Here the solid torus is TauCeti's `SolidTorus = D² × S¹` (disc coordinate first, core circle
second), and its boundary torus is parametrized by
`SolidTorus.boundaryInclusion : S¹ × S¹ → D² × S¹`.

* `TopComb.sigmaTwist k`: the map `(u, w) ↦ (w^k u^{1-k}, w^{k+1} u^{-k})` of the torus
  `S¹ × S¹` (disc boundary `u`, core `w`). In the coordinates `(x, y) = (w, u)` of
  `S¹ × D²` (core first) it is `(x, y) ↦ (x^{k+1} y^{-k}, x^k y^{1-k})`, the linear map with
  matrix `[[k+1, -k], [k, 1-k]]`, which is the `k`-th power of `(x, y) ↦ (x² y⁻¹, x)`
  (`TopComb.sigmaTwist_add`, `TopComb.sigmaTwist_one`).
* `TopComb.nonempty_homeomorph_lensSpace_of_adjunction`: an adjunction space of two solid tori
  along `sigmaTwist k` on the boundary torus is homeomorphic to `L(k, 1)`, `k ≥ 1`.
* `TopComb.nonempty_homeomorph_lensSpace_sigmaGluing`: the same for the explicit adjunction
  space `TopComb.SigmaGluing k`.

## The argument

The two pieces `‖z₀‖ ≤ ‖z₁‖` and `‖z₁‖ ≤ ‖z₀‖` of `L(k, 1)` are parametrized by TauCeti's closed
embeddings `LensSpace.leftEmbedding` (twist `e = k + 1`) and `LensSpace.rightEmbedding` (twist
`e = 1 - k`). The first solid torus is sent by `(u, w) ↦ leftEmbedding (ū, w)`, the second by
`rightEmbedding`. Writing `w = v^k`, both send a boundary point `(u, w)` of the first and its
image `sigmaTwist k (u, w)` in the second to the class of `(ū v^{k+1}, v)/√2`. The images cover
`L(k, 1)` and meet only on the common boundary torus, so the induced map from the compact
adjunction space is a homeomorphism (`TopComb.AdjunctionSpace.homeomorphOfDesc`).
-/

@[expose] public section

noncomputable section

open Set Topology Function Metric TauCeti

namespace TopComb

/-! ### The twist of the boundary torus -/

/-- **The twist `φ^k` of the boundary torus**, in the coordinates `(u, w)` of
`SolidTorus.boundaryInclusion` (disc boundary `u`, core `w`): `(u, w) ↦ (w^k u^{1-k},
w^{k+1} u^{-k})`. In the coordinates `(x, y) = (w, u)` it is the linear map
`(x, y) ↦ (x^{k+1} y^{-k}, x^k y^{1-k})` with matrix `[[k+1, -k], [k, 1-k]]`. -/
def sigmaTwist (k : ℤ) (c : Circle × Circle) : Circle × Circle :=
  (c.2 ^ k * c.1 ^ (1 - k), c.2 ^ (k + 1) * c.1 ^ (-k))

theorem sigmaTwist_apply (k : ℤ) (c : Circle × Circle) :
    sigmaTwist k c = (c.2 ^ k * c.1 ^ (1 - k), c.2 ^ (k + 1) * c.1 ^ (-k)) :=
  rfl

/-- `φ⁰` is the identity. -/
@[simp]
theorem sigmaTwist_zero (c : Circle × Circle) : sigmaTwist 0 c = c := by
  simp [sigmaTwist]

/-- `φ(x, y) = (x² y⁻¹, x)` in the coordinates `(x, y) = (w, u)`. -/
theorem sigmaTwist_one (c : Circle × Circle) : sigmaTwist 1 c = (c.2, c.2 ^ 2 * c.1⁻¹) := by
  simp only [sigmaTwist, zpow_one, sub_self, zpow_zero, mul_one, Prod.mk.injEq, true_and]
  norm_num

/-- The twists form a one-parameter group: `φ^{a+b} = φ^a ∘ φ^b`. -/
theorem sigmaTwist_add (a b : ℤ) (c : Circle × Circle) :
    sigmaTwist (a + b) c = sigmaTwist a (sigmaTwist b c) := by
  obtain ⟨u, w⟩ := c
  simp only [sigmaTwist, mul_zpow, ← zpow_mul, Prod.mk.injEq]
  constructor
  · calc w ^ (a + b) * u ^ (1 - (a + b))
        = w ^ ((b + 1) * a + b * (1 - a)) * u ^ (-b * a + (1 - b) * (1 - a)) := by ring_nf
      _ = _ := by rw [zpow_add, zpow_add]; ac_rfl
  · calc w ^ (a + b + 1) * u ^ (-(a + b))
        = w ^ ((b + 1) * (a + 1) + b * (-a)) * u ^ (-b * (a + 1) + (1 - b) * (-a)) := by ring_nf
      _ = _ := by rw [zpow_add, zpow_add]; ac_rfl

/-! ### The lens space `L(k, 1)` as two solid tori -/

section Lens

variable (k : ℕ) [NeZero k]

omit [NeZero k] in
/-- The twist `k + 1` of the left handlebody of `L(k, 1)`. -/
theorem lensLeft_twist :
    (((k + 1 : ℕ) : ℤ) : ZMod k) * ((![1, 1] : Fin 2 → (ZMod k)ˣ) 1 : ZMod k) =
      ((![1, 1] : Fin 2 → (ZMod k)ˣ) 0 : ZMod k) := by
  simp

omit [NeZero k] in
/-- The twist `1 - k` of the right handlebody of `L(k, 1)`. -/
theorem lensRight_twist :
    ((1 - k : ℤ) : ZMod k) * ((![1, 1] : Fin 2 → (ZMod k)ˣ) 0 : ZMod k) =
      ((![1, 1] : Fin 2 → (ZMod k)ˣ) 1 : ZMod k) := by
  simp

/-- The first solid torus of `L(k, 1)`: `(u, w) ↦ leftEmbedding (ū, w)`. -/
def lensLeftMap : C(SolidTorus, LensSpace k ![1, 1]) :=
  (LensSpace.leftEmbedding (lensLeft_twist k)).comp
    ⟨SolidTorus.conjDisc, SolidTorus.conjDisc.continuous⟩

theorem lensLeftMap_apply (x : SolidTorus) :
    lensLeftMap k x = LensSpace.leftEmbedding (lensLeft_twist k) (SolidTorus.conjDisc x) :=
  rfl

/-- The second solid torus of `L(k, 1)`: `rightEmbedding`. -/
def lensRightMap : C(SolidTorus, LensSpace k ![1, 1]) :=
  LensSpace.rightEmbedding (lensRight_twist k)

theorem lensLeftMap_injective : Injective (lensLeftMap k) :=
  (LensSpace.isClosedEmbedding_leftEmbedding _).injective.comp SolidTorus.conjDisc.injective

theorem lensRightMap_injective : Injective (lensRightMap k) :=
  (LensSpace.isClosedEmbedding_rightEmbedding _).injective

/-- The two solid tori cover `L(k, 1)`. -/
theorem lensMap_cover (t : LensSpace k ![1, 1]) :
    t ∈ range (lensLeftMap k) ∨ t ∈ range (lensRightMap k) := by
  have hl : range (lensLeftMap k) = range (LensSpace.leftEmbedding (lensLeft_twist k)) := by
    simp only [lensLeftMap, ContinuousMap.coe_comp, ContinuousMap.coe_mk]
    rw [range_comp, SolidTorus.conjDisc.range_coe, image_univ]
  rw [hl, lensRightMap, LensSpace.range_leftEmbedding, LensSpace.range_rightEmbedding]
  obtain ⟨s, rfl⟩ := LensSpace.mk_surjective k ![1, 1] t
  rcases le_total ‖(s : EuclideanSpace ℂ (Fin 2)) 0‖ ‖(s : EuclideanSpace ℂ (Fin 2)) 1‖ with h | h
  exacts [.inl ⟨s, h, rfl⟩, .inr ⟨s, h, rfl⟩]

/-- Points of the two solid tori with the same image lie on the boundary of the first. -/
theorem norm_eq_one_of_lensLeftMap_eq {x y : SolidTorus} (h : lensLeftMap k x = lensRightMap k y) :
    ‖(x.1 : ℂ)‖ = 1 := by
  rw [lensLeftMap_apply, lensRightMap] at h
  have := LensSpace.norm_eq_one_of_leftEmbedding_eq_rightEmbedding _ _ h
  rw [SolidTorus.coe_conjDisc_fst, Complex.norm_conj] at this
  exact this

omit [NeZero k] in
/-- The circle identity behind the gluing: `v^{k k} u^{1-k} (u⁻¹ v^{k+1})^{1-k} = v`. -/
private theorem circle_identity (u v : Circle) :
    v ^ ((k : ℤ) * k) * u ^ (1 - (k : ℤ)) * (u⁻¹ * v ^ ((k : ℤ) + 1)) ^ (1 - (k : ℤ)) = v := by
  rw [mul_zpow, inv_zpow', ← zpow_mul]
  calc v ^ ((k : ℤ) * k) * u ^ (1 - (k : ℤ)) *
        (u ^ (-(1 - (k : ℤ))) * v ^ (((k : ℤ) + 1) * (1 - k)))
      = v ^ ((k : ℤ) * k + ((k : ℤ) + 1) * (1 - k)) * u ^ (1 - (k : ℤ) + -(1 - (k : ℤ))) := by
        rw [zpow_add, zpow_add]; ac_rfl
    _ = v := by
        rw [show (k : ℤ) * k + ((k : ℤ) + 1) * (1 - k) = 1 by ring,
          show 1 - (k : ℤ) + -(1 - (k : ℤ)) = 0 by ring, zpow_one, zpow_zero, mul_one]

/-- **The gluing.** A boundary point `(u, w)` of the first solid torus and its image under
`sigmaTwist k` in the second have the same image in `L(k, 1)`. -/
theorem lensLeftMap_boundaryInclusion (c : Circle × Circle) :
    lensLeftMap k (SolidTorus.boundaryInclusion c) =
      lensRightMap k (SolidTorus.boundaryInclusion (sigmaTwist k c)) := by
  obtain ⟨u, w⟩ := c
  obtain ⟨v, rfl⟩ : ∃ v : Circle, v ^ k = w := (Circle.isQuotientCoveringMap_npow k).surjective w
  have hL : SolidTorus.conjDisc (SolidTorus.boundaryInclusion (u, v ^ k)) =
      (⟨((u⁻¹ : Circle) : ℂ), mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩, v ^ k) := by
    refine Prod.ext (Subtype.ext ?_)
      ((SolidTorus.conjDisc_snd _).trans (SolidTorus.boundaryInclusion_snd _))
    rw [SolidTorus.coe_conjDisc_fst, SolidTorus.coe_boundaryInclusion_fst, Circle.coe_inv_eq_conj]
  have hw : (v ^ k) ^ ((k : ℤ) + 1) * u ^ (-(k : ℤ)) = (u⁻¹ * v ^ (((k + 1 : ℕ) : ℤ))) ^ k := by
    rw [mul_pow, mul_comm]
    congr 1
    · rw [inv_pow, zpow_neg, zpow_natCast]
    · rw [← zpow_natCast v k, ← zpow_mul, ← zpow_natCast (v ^ _) k, ← zpow_mul]
      congr 1
      push_cast
      ring
  have hR : SolidTorus.boundaryInclusion (sigmaTwist k (u, v ^ k)) =
      (⟨(((v ^ k) ^ (k : ℤ) * u ^ (1 - (k : ℤ)) : Circle) : ℂ),
        mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩,
        (u⁻¹ * v ^ (((k + 1 : ℕ) : ℤ))) ^ k) := by
    refine Prod.ext (Subtype.ext ?_) ?_
    · simp [sigmaTwist]
    · simpa [sigmaTwist] using hw
  rw [lensLeftMap_apply, lensRightMap, hL, hR, LensSpace.leftEmbedding_apply,
    LensSpace.rightEmbedding_apply]
  refine congrArg _ (Subtype.ext ?_)
  have hn : ∀ z : Circle, √(1 + ‖(z : ℂ)‖ ^ 2) = √2 := fun z => by
    rw [Circle.norm_coe]; norm_num
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, LensSpace.coe_leftCover_apply_zero,
      LensSpace.coe_rightCover_apply_zero,
      hn, Circle.coe_mul]
    norm_num [norm_mul]
  · simp only [Fin.mk_one, LensSpace.coe_leftCover_apply_one, LensSpace.coe_rightCover_apply_one,
      hn, ← Circle.coe_mul]
    congr 2
    rw [← zpow_natCast v k, ← zpow_mul]
    push_cast
    exact (circle_identity k u v).symm

/-- **Two solid tori glued along `φ^k` form `L(k, 1)`.** Let `Y ∪_f X` be an adjunction space
of two solid tori: homeomorphisms `X ≅ D² × S¹` and `Y ≅ D² × S¹` carry `A` to the boundary torus,
and `f` is the twist `sigmaTwist k` of the boundary tori. Then `Y ∪_f X` is homeomorphic to the
lens space `L(k, 1)`, `k ≥ 1`. -/
theorem nonempty_homeomorph_lensSpace_of_adjunction {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {A : Set X} {f : A → Y} (eX : X ≃ₜ SolidTorus) (eY : Y ≃ₜ SolidTorus)
    (hA : ∀ x, x ∈ A ↔ ‖((eX x).1 : ℂ)‖ = 1)
    (hf : ∀ (a : A) (c : Circle × Circle), eX a = SolidTorus.boundaryInclusion c →
      eY (f a) = SolidTorus.boundaryInclusion (sigmaTwist k c)) :
    Nonempty (AdjunctionSpace A f ≃ₜ LensSpace k ![1, 1]) := by
  have : CompactSpace X := eX.symm.compactSpace
  have : CompactSpace Y := eY.symm.compactSpace
  let p : C(X, LensSpace k ![1, 1]) := (lensLeftMap k).comp ⟨eX, eX.continuous⟩
  let q : C(Y, LensSpace k ![1, 1]) := (lensRightMap k).comp ⟨eY, eY.continuous⟩
  have hpq : ∀ a : A, p a = q (f a) := by
    intro a
    have ha := (hA a).1 a.2
    have hc : eX a =
        SolidTorus.boundaryInclusion (⟨(eX a).1, mem_sphere_zero_iff_norm.2 ha⟩, (eX a).2) :=
      Prod.ext (Subtype.ext (by simp)) (by simp)
    simp only [p, q, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    rw [hc, lensLeftMap_boundaryInclusion, hf a _ hc]
  refine ⟨AdjunctionSpace.homeomorphOfDesc p q hpq
    ⟨AdjunctionSpace.injective_desc p q hpq ((lensRightMap_injective k).comp eY.injective)
      (((lensLeftMap_injective k).comp eX.injective).injOn)
      fun x hx y h => hx ((hA x).2 (norm_eq_one_of_lensLeftMap_eq k h)),
    AdjunctionSpace.surjective_desc p q hpq fun t => ?_⟩⟩
  rcases lensMap_cover k t with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · exact .inl ⟨eX.symm x, by simp [p]⟩
  · exact .inr ⟨eY.symm y, by simp [q]⟩

end Lens

/-! ### The explicit model -/

/-- The boundary torus `{‖u‖ = 1}` of the solid torus `D² × S¹`. -/
def solidTorusBoundary : Set SolidTorus := {x | ‖(x.1 : ℂ)‖ = 1}

/-- The coordinates `(u, w) ∈ S¹ × S¹` of a point of the boundary torus. -/
def boundaryToCircles (x : solidTorusBoundary) : Circle × Circle :=
  (⟨(x.1.1 : ℂ), mem_sphere_zero_iff_norm.2 x.2⟩, x.1.2)

theorem boundaryInclusion_boundaryToCircles (x : solidTorusBoundary) :
    SolidTorus.boundaryInclusion (boundaryToCircles x) = x :=
  Prod.ext (Subtype.ext (by simp [boundaryToCircles])) (by simp [boundaryToCircles])

/-- The gluing map `A → D² × S¹` of `Σ_k^3`: the twist `φ^k` of the boundary torus. -/
def sigmaGluing (k : ℤ) (x : solidTorusBoundary) : SolidTorus :=
  SolidTorus.boundaryInclusion (sigmaTwist k (boundaryToCircles x))

/-- **The adjunction space `D² × S¹ ∪_{φ^k} D² × S¹`** of two solid tori glued along the twist
`sigmaTwist k` of their boundary tori. -/
abbrev SigmaGluing (k : ℤ) : Type :=
  AdjunctionSpace solidTorusBoundary (sigmaGluing k)

/-- **`D² × S¹ ∪_{φ^k} D² × S¹ ≅ L(k, 1)`** for `k ≥ 1`. -/
theorem nonempty_homeomorph_lensSpace_sigmaGluing (k : ℕ) [NeZero k] :
    Nonempty (SigmaGluing k ≃ₜ LensSpace k ![1, 1]) :=
  nonempty_homeomorph_lensSpace_of_adjunction k (Homeomorph.refl _) (Homeomorph.refl _)
    (fun _ => Iff.rfl) fun a c hc => by
      have : boundaryToCircles a = c := by
        have h := (boundaryInclusion_boundaryToCircles a).trans hc
        have h1 := congrArg (fun x : SolidTorus => (x.1 : ℂ)) h
        have h2 := congrArg Prod.snd h
        simp only [SolidTorus.coe_boundaryInclusion_fst, SolidTorus.boundaryInclusion_snd] at h1 h2
        exact Prod.ext (Subtype.ext h1) h2
      simp [sigmaGluing, this]

end TopComb
