module

public import TopComb.TransformationGroups.Pullback
public import TopComb.TransformationGroups.TwoOrbitExamples.CrossSections

/-!
# Pull-backs of `G`-spaces over `X`

For a `G`-space `W` over `X` and a map `f : Y → X`, the pull-back `f*W` is a `G`-space over `Y`
(Section I.6(B) of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), p. 47). It is used in Examples V.5.2 and V.6.3 for `Y = X` a disk and `f` a map of degree
`k` on the boundary.

* `TopComb.SpaceOver.pullback s f hσ`: the `G`-space `f*W` over `Y`, with orbit types `τ ∘ f`.
* `TopComb.SpaceOver.pullbackPoint`: the points `(y, w)`, `f(y) = p(w)`, of `f*W`.
* `TopComb.SpaceOver.IsCrossSection.pullback`: pull-backs of cross sections.
* `TopComb.SpaceOver.pullbackMap`: maps `a : Y → Y` with `f ∘ a = f` act on `f*W`.
-/

@[expose] public section

noncomputable section

open Set Topology Function MulAction

namespace TopComb

namespace SpaceOver

variable {G : Type*} [Group G] [TopologicalSpace G] {X Y : Type*} [TopologicalSpace X]
  [TopologicalSpace Y] {τ : X → OrbitType G} {W : Type*} [TopologicalSpace W] [MulAction G W]
  (s : SpaceOver τ W) (f : C(Y, X))

/-- The map `Y → W/G` of `f : Y → X ≅ W/G`. -/
def classifyingMap : C(Y, orbitRel.Quotient G W) :=
  ⟨fun y => s.homeo.symm (f y), s.homeo.symm.continuous.comp f.continuous⟩

/-- **The total space of the pull-back `f*W`**: the pairs `(y, w)` with `f(y) = p(w)`. -/
abbrev PullbackSpace : Type _ := Pullback (s.classifyingMap f)

omit [TopologicalSpace G] in
theorem apply_fst (z : s.PullbackSpace f) :
    s.proj (Pullback.snd (s.classifyingMap f) z) = f (Pullback.fst (s.classifyingMap f) z) := by
  have h := Pullback.apply_fst z
  exact (s.homeo.symm_apply_eq.1 h).symm

/-- The point `(y, w)` of `f*W`, `f(y) = p(w)`. -/
def pullbackPoint (y : Y) (w : W) (h : s.proj w = f y) : s.PullbackSpace f :=
  Pullback.mk y w (s.homeo.symm_apply_eq.2 h.symm)

variable [ContinuousConstSMul G W]

/-- **The pull-back `f*W` as a `G`-space over `Y`**, with the orbit types `τ ∘ f` (Bredon,
*Introduction to Compact Transformation Groups*, Section I.6(B) (p. 47) and Exercise I.5
(p. 68)). -/
def pullback {σ : Y → OrbitType G} (hσ : ∀ y, σ y = τ (f y)) : SpaceOver σ (s.PullbackSpace f) where
  homeo := Pullback.orbitHomeomorph _
  orbitStructure_homeo q := by
    rw [Pullback.orbitStructure_eq, hσ, ← s.orbitStructure_homeo]
    exact congrArg τ (s.homeo.apply_symm_apply _).symm

theorem pullback_proj {σ : Y → OrbitType G} (hσ : ∀ y, σ y = τ (f y)) (z : s.PullbackSpace f) :
    (s.pullback f hσ).proj z = Pullback.fst _ z :=
  rfl

/-- **Self-maps over `X` act on the pull-back**: for `a : Y → Y` with `f ∘ a = f`, the map
`(y, w) ↦ (a(y), w)` of `f*W`. -/
def pullbackMap (a : C(Y, Y)) (ha : ∀ y, f (a y) = f y) :
    EquivariantMap G (s.PullbackSpace f) (s.PullbackSpace f) where
  toFun z := s.pullbackPoint f (a (Pullback.fst _ z)) (Pullback.snd _ z)
    ((s.apply_fst f z).trans (ha _).symm)
  continuous_toFun := ((a.continuous.comp (Pullback.fst _).continuous).prodMk
    (Pullback.snd _).continuous).subtype_mk _
  map_smul' _ _ := rfl

omit [TopologicalSpace G] [ContinuousConstSMul G W] in
theorem pullbackMap_apply (a : C(Y, Y)) (ha : ∀ y, f (a y) = f y) (z : s.PullbackSpace f) :
    s.pullbackMap f a ha z = s.pullbackPoint f (a (Pullback.fst _ z)) (Pullback.snd _ z)
      ((s.apply_fst f z).trans (ha _).symm) :=
  rfl

end SpaceOver

section CrossSection

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] {H K : Subgroup G} {hHK : H ≤ K}
  {B X B' Y : Type u} [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace B']
  [TopologicalSpace Y] {c : BoundaryCollar B X} {c' : BoundaryCollar B' Y} {τ : X → OrbitType G}
  {W : Type*} [TopologicalSpace W] [MulAction G W] [ContinuousConstSMul G W]

/-- **Pull-backs of cross sections**: if `f : Y → X` maps the boundary to the boundary by
`β : B' → B` and the complement of the boundary to the complement, a cross section of `W` with
boundary map `g` gives the cross section `y ↦ (y, x(f(y)))` of `f*W` with boundary map `g ∘ β`. -/
theorem SpaceOver.IsCrossSection.pullback {s : SpaceOver τ W} {x : C(X, W)}
    {g : C(B, NormalizerQuotient H ⧸ normalizerInfQuotient hHK)}
    (hx : s.IsCrossSection hHK c x g) (f : C(Y, X)) {σ : Y → OrbitType G}
    (hσ : ∀ y, σ y = τ (f y)) (β : C(B', B)) (hβ : ∀ b, f (c'.onI (b, 0)) = c.onI (β b, 0))
    (hf : ∀ y, (∀ b, y ≠ c'.onI (b, 0)) → ∀ b, f y ≠ c.onI (b, 0)) :
    (s.pullback f hσ).IsCrossSection hHK c'
      ⟨fun y => s.pullbackPoint f y (x (f y)) (hx.proj_apply _),
        (continuous_id.prodMk (x.continuous.comp f.continuous)).subtype_mk _⟩ (g.comp β) := by
  refine ⟨fun y => rfl, fun y hy => ?_, fun b n hn a => ?_⟩
  · exact (Pullback.stabilizer_eq _).trans (hx.stabilizer_eq _ (hf y hy))
  · refine Iff.trans ?_ (hx.mem_stabilizer_iff (β b) n hn a)
    rw [← hβ]
    change a ∈ stabilizer G (s.pullbackPoint f _ _ (hx.proj_apply _)) ↔ _
    rw [Pullback.stabilizer_eq]
    rfl

end CrossSection

end TopComb
