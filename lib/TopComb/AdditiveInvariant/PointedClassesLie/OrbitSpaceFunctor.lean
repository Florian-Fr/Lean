module

public import TopComb.GCW.OrbitComplex
public import TopComb.AdditiveInvariant.PointedClasses.ConeComplex
public import TopComb.AdditiveInvariant.PointedClasses.ConeInvariance
public import TopComb.AdditiveInvariant.PointedClasses.ConeHomology

/-!
# The orbit space of a pointed space for a normal subgroup

Let `N` be a normal subgroup of `G`. The functor `X ↦ X/N` from pointed `G`-spaces to pointed
`G/N`-spaces (`PointedGSpace.orbitFunctor N`) preserves homotopies and homotopy equivalences, and it
commutes with mapping cones (`PointedGSpace.orbitConeIso`). If `G/N` is discrete, then `X/N` is a
pointed `G/N`-complex for every pointed `G`-complex `X`, with the same dimension.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory MulAction unitInterval

namespace TopComb.PointedGSpace

variable {G : Type} [Group G] (N : Subgroup G) [N.Normal] {X Y Z : PointedGSpace.{0} G}

/-- **The pointed `G/N`-space `X/N`** of a pointed `G`-space `X`. -/
def orbit (X : PointedGSpace.{0} G) : PointedGSpace.{0} (G ⧸ N) where
  carrier := orbitRel.Quotient N X
  pt := OrbitProjection.proj N X.pt
  smul_pt q := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact congrArg (OrbitProjection.proj N) (X.smul_pt g)

/-- The projection `X → X/N`. -/
def orbitMk (x : X) : orbit N X := OrbitProjection.proj N x

variable {N}

/-- The projection maps the base point to the base point. -/
theorem orbitMk_pt : orbitMk N X.pt = (orbit N X).pt := rfl

/-- The projection `X → X/N` is equivariant. -/
theorem smul_orbitMk (g : G) (x : X) : (g : G ⧸ N) • orbitMk N x = orbitMk N (g • x) := rfl

/-- Two points have the same image in `X/N` if and only if they lie in one orbit of `N`. -/
theorem orbitMk_eq_iff {x y : X} : orbitMk N x = orbitMk N y ↔ ∃ n : N, (n : G) • y = x :=
  OrbitProjection.proj_eq N

/-- The projection `X → X/N` is surjective. -/
theorem orbitMk_surjective : Function.Surjective (orbitMk N (X := X)) := Quotient.mk_surjective

/-- Only the base point is mapped to the base point of `X/N`. -/
theorem orbitMk_eq_pt_iff {x : X} : orbitMk N x = (orbit N X).pt ↔ x = X.pt := by
  rw [← orbitMk_pt, orbitMk_eq_iff]
  exact ⟨fun ⟨n, h⟩ ↦ h.symm.trans (X.smul_pt n), fun h ↦ ⟨1, by rw [h, X.smul_pt]⟩⟩

/-- The projection `X → X/N` is a quotient map. -/
theorem isQuotientMap_orbitMk : IsQuotientMap (orbitMk N (X := X)) := isQuotientMap_quotient_mk'

/-- The projection `X → X/N` is continuous. -/
theorem continuous_orbitMk : Continuous (orbitMk N (X := X)) := isQuotientMap_orbitMk.continuous

/-- Two pointed maps on `X/N` are equal if their compositions with the projection are equal. -/
theorem orbit_hom_ext {A : PointedGSpace.{0} (G ⧸ N)} {f f' : orbit N X ⟶ A}
    (h : ∀ x, (map f).1 (orbitMk N x) = (map f').1 (orbitMk N x)) : f = f' :=
  hom_ext_apply fun z ↦ by
    obtain ⟨x, rfl⟩ := orbitMk_surjective z
    exact h x

/-- The pointed `G/N`-map on `X/N` which is given by a function on `X`. -/
def orbitDesc {A : PointedGSpace.{0} (G ⧸ N)} (F : X → A) (hF : Continuous F)
    (hG : ∀ (g : G) x, F (g • x) = (g : G ⧸ N) • F x) (hp : F X.pt = A.pt) : orbit N X ⟶ A :=
  ⟨⟨⟨Quotient.lift F fun a b h ↦ by
    obtain ⟨n, rfl⟩ := h
    exact (hG n b).trans ((congrArg (· • F b) ((QuotientGroup.eq_one_iff (n : G)).2 n.2)).trans
      (one_smul _ _)), hF.quotient_lift _⟩, fun q z ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨x, rfl⟩ := orbitMk_surjective z
    exact hG g x⟩, hp⟩

/-- The values of the map induced on `X/N`. -/
theorem orbitDesc_orbitMk {A : PointedGSpace.{0} (G ⧸ N)} (F : X → A) (hF : Continuous F)
    (hG : ∀ (g : G) x, F (g • x) = (g : G ⧸ N) • F x) (hp : F X.pt = A.pt) (x : X) :
    (map (orbitDesc F hF hG hp)).1 (orbitMk N x) = F x := rfl

variable (N) in
/-- The map `X/N → Y/N` of a pointed `G`-map `X → Y`. -/
def orbitMap (f : X ⟶ Y) : orbit N X ⟶ orbit N Y :=
  orbitDesc (fun x ↦ orbitMk N ((map f).1 x)) (continuous_orbitMk.comp (map f).1.continuous)
    (fun g x ↦ congrArg (orbitMk N) ((map f).1.map_smul g x)) (congrArg (orbitMk N) (map f).2)

/-- The values of the map `X/N → Y/N` induced by a map `X → Y`. -/
theorem orbitMap_orbitMk (f : X ⟶ Y) (x : X) :
    (map (orbitMap N f)).1 (orbitMk N x) = orbitMk N ((map f).1 x) := rfl

variable (N) in
/-- **The functor `X ↦ X/N`** from pointed `G`-spaces to pointed `G/N`-spaces. -/
def orbitFunctor : PointedGSpace.{0} G ⥤ PointedGSpace.{0} (G ⧸ N) where
  obj := orbit N
  map := orbitMap N
  map_id _ := orbit_hom_ext fun _ ↦ rfl
  map_comp _ _ := orbit_hom_ext fun _ ↦ rfl

section Action

variable [TopologicalSpace G] [IsTopologicalGroup G]

instance continuousSMul_orbit [ContinuousSMul G X] : ContinuousSMul (G ⧸ N) (orbit N X) :=
  OrbitProjection.continuousSMul N

end Action

section Homotopies

variable [ContinuousConstSMul G X]

/-- The projection `X → X/N` is an open quotient map. -/
theorem isOpenQuotientMap_orbitMk :
    IsOpenQuotientMap (orbitMk N (X := X)) :=
  MulAction.isOpenQuotientMap_quotientMk (Γ := N) (T := X)

/-- Homotopic maps induce homotopic maps of the orbit spaces. -/
theorem Homotopic.orbit {f f' : X ⟶ Y} (h : Homotopic f f') :
    Homotopic (orbitMap N f) (orbitMap N f') := by
  obtain ⟨H, hH⟩ := h
  have hc : Continuous fun p : I × X ↦ orbitMk N (H p) := continuous_orbitMk.comp H.1.1.continuous
  let F (t : I) : PointedGSpace.orbit N X ⟶ PointedGSpace.orbit N Y :=
    orbitDesc (fun x ↦ orbitMk N (H (t, x)))
      (hc.comp (continuous_const.prodMk continuous_id)) (fun g x ↦ congrArg (orbitMk N) (H.2 t g x))
      (congrArg (orbitMk N) (hH t))
  refine ⟨⟨⟨⟨fun p ↦ (map (F p.1)).1 p.2, ?_⟩, fun z ↦ ?_, fun z ↦ ?_⟩, fun t q z ↦ ?_⟩, fun t ↦ ?_⟩
  · exact (IsOpenQuotientMap.id.prodMap (isOpenQuotientMap_orbitMk (N := N) (X := X)))
      |>.isQuotientMap.continuous_iff.2 hc
  · obtain ⟨x, rfl⟩ := orbitMk_surjective z
    exact congrArg (orbitMk N) (H.1.map_zero_left x)
  · obtain ⟨x, rfl⟩ := orbitMk_surjective z
    exact congrArg (orbitMk N) (H.1.map_one_left x)
  · exact (map (F t)).1.map_smul q z
  · exact (map (F t)).2

/-- A pointed `G`-homotopy equivalence induces a homotopy equivalence of the orbit spaces. -/
theorem IsHomotopyEquivalence.orbit [ContinuousConstSMul G Y] {f : X ⟶ Y}
    (h : IsHomotopyEquivalence f) : IsHomotopyEquivalence (orbitMap N f) := by
  obtain ⟨g, h₁, h₂⟩ := h
  refine ⟨orbitMap N g, ?_, ?_⟩
  · have := h₁.orbit (N := N)
    rwa [show orbitMap N (f ≫ g) = orbitMap N f ≫ orbitMap N g from
      (orbitFunctor N).map_comp f g, show orbitMap N (𝟙 X) = 𝟙 _ from
      (orbitFunctor N).map_id X] at this
  · have := h₂.orbit (N := N)
    rwa [show orbitMap N (g ≫ f) = orbitMap N g ≫ orbitMap N f from
      (orbitFunctor N).map_comp g f, show orbitMap N (𝟙 Y) = 𝟙 _ from
      (orbitFunctor N).map_id Y] at this

/-- Pointed `G`-spaces of the same homotopy type have orbit spaces of the same homotopy type. -/
theorem HomotopyEquivalent.orbit [ContinuousConstSMul G Y] (h : HomotopyEquivalent X Y) :
    HomotopyEquivalent (orbit N X) (orbit N Y) :=
  let ⟨_, hf⟩ := h
  ⟨_, hf.orbit (N := N)⟩

/-! ### Mapping cones -/

omit [ContinuousConstSMul G X] in
/-- The image of a point of the cylinder depends only on its orbit. -/
theorem orbitMk_conePoint (f : X ⟶ Y) (n : N) (x : X) (t : I) :
    orbitMk N (conePoint f ((n : G) • x) t) = orbitMk N (conePoint f x t) :=
  orbitMk_eq_iff.2 ⟨n, rfl⟩

omit [ContinuousConstSMul G X] in
/-- The map `C(f)/N → C(f/N)`. -/
def orbitConeHom (f : X ⟶ Y) : orbit N (cone f) ⟶ cone (orbitMap N f) :=
  orbitDesc (MappingCone.lift X.smul_pt (map f) (fun x t ↦ conePoint (orbitMap N f) (orbitMk N x) t)
      (fun y ↦ (map (coneIncl (orbitMap N f))).1 (orbitMk N y))
      (fun _ ↦ (conePoint_zero (orbitMap N f) _).trans (map (coneIncl (orbitMap N f))).2.symm)
      (fun t ↦ (conePoint_pt (orbitMap N f) t).trans (map (coneIncl (orbitMap N f))).2.symm)
      fun x ↦ conePoint_one (orbitMap N f) _)
    (MappingCone.continuous_lift _ _ _ _ _
      ((continuous_conePoint (orbitMap N f)).comp
        ((continuous_orbitMk.comp continuous_fst).prodMk continuous_snd))
      ((map (coneIncl (orbitMap N f))).1.continuous.comp continuous_orbitMk))
    (fun g z ↦ by
      obtain ⟨y, rfl⟩ | ⟨x, t, -, rfl⟩ := cone_cases z
      · exact (map (coneIncl (orbitMap N f))).1.map_smul (g : G ⧸ N) (orbitMk N y)
      · rfl)
    (map (coneIncl (orbitMap N f))).2

/-- The map `C(f/N) → C(f)/N`. -/
def coneOrbitHom (f : X ⟶ Y) : cone (orbitMap N f) ⟶ orbit N (cone f) :=
  coneDesc (orbitMap N f) (fun z t ↦ (map (orbitMap N (conePointHom f t))).1 z)
    (orbitMap N (coneIncl f))
    ((isOpenQuotientMap_orbitMk (N := N) (X := X)).prodMap IsOpenQuotientMap.id
      |>.isQuotientMap.continuous_iff.2 (continuous_orbitMk.comp (continuous_conePoint f)))
    (fun g z t ↦ (map (orbitMap N (conePointHom f t))).1.map_smul g z)
    (fun z ↦ by
      obtain ⟨x, rfl⟩ := orbitMk_surjective z
      exact congrArg (orbitMk N) (conePoint_zero f x))
    (fun t ↦ (map (orbitMap N (conePointHom f t))).2)
    (fun z ↦ by
      obtain ⟨x, rfl⟩ := orbitMk_surjective z
      exact congrArg (orbitMk N) (conePoint_one f x))

/-- **`C(f)/N ≅ C(f/N)`**: the passage to orbit spaces commutes with mapping cones. -/
def orbitConeIso (f : X ⟶ Y) : orbit N (cone f) ≅ cone (orbitMap N f) where
  hom := orbitConeHom f
  inv := coneOrbitHom f
  hom_inv_id := orbit_hom_ext fun z ↦ by
    induction z using MappingCone.induction with
    | hcone x t => rfl
    | hincl y => rfl
  inv_hom_id := cone_hom_ext _
    (fun u t ↦ by
      obtain ⟨x, rfl⟩ := orbitMk_surjective u
      rfl)
    fun u ↦ by
      obtain ⟨y, rfl⟩ := orbitMk_surjective u
      rfl

/-- The passage to the orbit spaces maps the sequence of a mapping cone to a cofibration sequence.
-/
theorem isCofibrationSequence_orbitMap (f : X ⟶ Y) :
    IsCofibrationSequence (orbitMap N f) (orbitMap N (coneIncl f)) :=
  ⟨coneOrbitHom f, isHomotopyEquivalence_of_iso (orbitConeIso f).symm,
    .of_eq (orbit_hom_ext fun _ ↦ rfl)⟩

omit [ContinuousConstSMul G X] in
/-- The passage to orbit spaces preserves cofibration sequences. -/
theorem IsCofibrationSequence.orbit [TopologicalSpace G] [LocallyCompactSpace G]
    [ContinuousSMul G X] [ContinuousSMul G Y] [ContinuousSMul G Z] {f : X ⟶ Y} {p : Y ⟶ Z}
    (h : IsCofibrationSequence f p) : IsCofibrationSequence (orbitMap N f) (orbitMap N p) := by
  obtain ⟨e, he, hp⟩ := h
  have : ContinuousSMul G (cone f) := continuousSMul_cone f
  refine ⟨coneOrbitHom f ≫ orbitMap N e,
    (isHomotopyEquivalence_of_iso (orbitConeIso f).symm).comp he.orbit, ?_⟩
  have h₁ := hp.orbit (N := N)
  have h₂ : coneIncl (orbitMap N f) ≫ coneOrbitHom f ≫ orbitMap N e = orbitMap N (coneIncl f ≫ e) :=
    orbit_hom_ext fun _ ↦ rfl
  rwa [h₂]

end Homotopies

/-! ### Complexes -/

section Complexes

variable [TopologicalSpace G] [DiscreteTopology (G ⧸ N)]

variable (N) in
/-- **The pointed `G/N`-complex `X/N`** of a pointed `G`-complex `X`. -/
theorem exists_orbitComplex (K : RelGCWComplex G (univ : Set X) {X.pt}) :
    ∃ K' : RelGCWComplex (G ⧸ N) (univ : Set (orbit N X)) {(orbit N X).pt},
      ∀ n, K'.skeletonLT n = orbitMk N '' K.skeletonLT n := by
  have h₁ : OrbitProjection.proj N '' (univ : Set X) = univ :=
    image_univ_of_surjective orbitMk_surjective
  have h₂ : OrbitProjection.proj N '' ({X.pt} : Set X) = {(orbit N X).pt} := image_singleton
  have hK' : ∃ K' : RelGCWComplex (G ⧸ N) (OrbitProjection.proj N '' (univ : Set X))
      (OrbitProjection.proj N '' ({X.pt} : Set X)),
      ∀ n, K'.skeletonLT n = orbitMk N '' K.skeletonLT n := ⟨K.orbitComplex N, fun _ ↦ rfl⟩
  rw [h₁, h₂] at hK'
  exact hK'

omit [TopologicalSpace G] [DiscreteTopology (G ⧸ N)] in
/-- If `G` acts freely on `X` outside the base point, then `G/N` acts freely on `X/N` outside the
base point. -/
theorem stabilizer_orbit (hfree : ∀ x : X, x ≠ X.pt → stabilizer G x = ⊥) (z : orbit N X)
    (hz : z ≠ (orbit N X).pt) : stabilizer (G ⧸ N) z = ⊥ := by
  refine RelGCWComplex.orbit_free (A := ({X.pt} : Set X)) (B := univ) N (fun x _ hx ↦ hfree x hx) z
    ?_ ?_
  · obtain ⟨x, rfl⟩ := orbitMk_surjective z
    exact ⟨x, trivial, rfl⟩
  · rintro ⟨x, rfl, rfl⟩
    exact hz rfl

end Complexes

end TopComb.PointedGSpace
