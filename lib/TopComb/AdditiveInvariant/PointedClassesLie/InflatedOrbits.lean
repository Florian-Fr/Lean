module

public import TopComb.AdditiveInvariant.PointedClassesLie.OrbitSpaceFunctor
public import TopComb.AdditiveInvariant.PointedClassesLie.IteratedSuspension
public import TopComb.EquivariantHomotopy.PicardRealization.ConeBoundary
public import TopComb.EquivariantHomotopy.RelativeHomotopySets.CofibrationDeformation
public import TopComb.EquivariantHomotopy.FamilyHomology.FamilyPair

/-!
# The homology of a space and of its orbit space

Let `N` be a normal subgroup of `G` with discrete quotient and `X` a pointed `G`-space. The
projection `X → X/N` induces homomorphisms `H̃_q(X) → H̃_q(X/N)` (`PointedGSpace.orbitHom N X q`),
which are natural for pointed `G`-maps. In order to compare the exact sequences of mapping cones,
the orbit space is regarded as a `G`-space (`PointedGSpace.inflOrbit N X`).

* `orbitHom_map`: naturality;
* `injective_orbitHom_iterSusp`: the injectivity in degree `q` for `X` gives the injectivity in
  degree `q + n` for `Σⁿ X`;
* `subsingleton_reducedHomology_of_orbit`: the comparison of the exact sequences of a mapping cone.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory MulAction unitInterval Function TopComb.GTopPair

namespace TopComb.PointedGSpace

variable {G : Type} [Group G] (N : Subgroup G) [N.Normal] {X Y Z : PointedGSpace.{0} G}

/-! ### The orbit space as a space with an action of the group -/

/-- A pointed `G/N`-space as a pointed `G`-space. -/
def inflate (A : PointedGSpace.{0} (G ⧸ N)) : PointedGSpace.{0} G :=
  letI : MulAction G A := MulAction.compHom _ (QuotientGroup.mk' N)
  ⟨A, A.pt, fun g ↦ A.smul_pt (g : G ⧸ N)⟩

/-- The orbit space `X/N` as a pointed `G`-space. -/
abbrev inflOrbit (X : PointedGSpace.{0} G) : PointedGSpace.{0} G := inflate N (orbit N X)

/-- The projection `X → X/N` as a pointed `G`-map. -/
def toInflOrbit (X : PointedGSpace.{0} G) : X ⟶ inflOrbit N X :=
  ⟨⟨⟨orbitMk N, continuous_orbitMk⟩, fun _ _ ↦ rfl⟩, rfl⟩

/-- The map `X/N → Y/N` of a pointed `G`-map `X → Y` as a pointed `G`-map. -/
def inflOrbitMap (f : X ⟶ Y) : inflOrbit N X ⟶ inflOrbit N Y :=
  ⟨⟨(map (orbitMap N f)).1.1, fun g z ↦ (map (orbitMap N f)).1.map_smul (g : G ⧸ N) z⟩,
    (map (orbitMap N f)).2⟩

variable {N}

/-- The projection `X → X/N` is natural. -/
theorem toInflOrbit_comp (f : X ⟶ Y) :
    toInflOrbit N X ≫ inflOrbitMap N f = f ≫ toInflOrbit N Y := rfl

/-- The pointed `G`-map on `X/N` given by a pointed `G`-map `X → A` which is constant on the orbits
of `N`. -/
def inflDesc {A : PointedGSpace.{0} G} (F : X ⟶ A)
    (hF : ∀ (n : N) x, (map F).1 ((n : G) • x) = (map F).1 x) : inflOrbit N X ⟶ A :=
  ⟨⟨⟨Quotient.lift (map F).1 fun a b h ↦ by
    obtain ⟨n, rfl⟩ := h
    exact hF n b, (map F).1.continuous.quotient_lift _⟩, fun g z ↦ by
    obtain ⟨x, rfl⟩ := orbitMk_surjective (N := N) (X := X) z
    exact (map F).1.map_smul g x⟩, (map F).2⟩

/-- The map induced on `X/N` composed with the projection is the given map. -/
theorem toInflOrbit_inflDesc {A : PointedGSpace.{0} G} (F : X ⟶ A)
    (hF : ∀ (n : N) x, (map F).1 ((n : G) • x) = (map F).1 x) :
    toInflOrbit N X ≫ inflDesc F hF = F := rfl

/-- The group `N` acts trivially on `X/N`. -/
theorem inflOrbit_smul_eq (n : N) (z : inflOrbit N X) : (n : G) • z = z :=
  (congrArg (· • (show orbit N X from z)) ((QuotientGroup.eq_one_iff (n : G)).2 n.2)).trans
    (one_smul (G ⧸ N) _)

section Action

variable [TopologicalSpace G] [IsTopologicalGroup G]

omit [IsTopologicalGroup G] in
instance continuousSMul_inflate {A : PointedGSpace.{0} (G ⧸ N)} [ContinuousSMul (G ⧸ N) A] :
    ContinuousSMul G (inflate N A) :=
  ⟨(continuous_smul (M := G ⧸ N) (X := A)).comp
    ((QuotientGroup.continuous_mk.comp continuous_fst).prodMk continuous_snd)⟩

/-- The cofibration of the cone of `X/N` for the action of `G`. -/
theorem isGCofibration_ends_inflOrbit [DiscreteTopology (G ⧸ N)] [ContinuousSMul G X]
    (h : isGComplex G X) :
    IsGCofibration G (ConeCylinder.ends (inflOrbit N X).pt :
      Set (ConeCylinder (inflOrbit N X))) := by
  have hc : IsGCofibration (G ⧸ N) (ConeCylinder.ends (orbit N X).pt :
      Set (ConeCylinder (orbit N X))) :=
    isGCofibration_ends ⟨(exists_orbitComplex N h.some).choose⟩
  have : ContinuousSMul (G ⧸ N) (ConeCylinder (orbit N X)) := ⟨(continuous_smul.comp
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      (continuous_snd.comp continuous_snd)⟩
  obtain ⟨H, φ, hHG, hφG, hH0, hHA, hφ, hH⟩ := hc.exists_invariant_deformation
  let A : SubMulAction G (ConeCylinder (inflOrbit N X)) :=
    { carrier := (ConeCylinder.ends (inflOrbit N X).pt : Set (ConeCylinder (inflOrbit N X)))
      smul_mem' := fun g z hz ↦ hc.2.1 (g : G ⧸ N) z hz }
  exact isGCofibration_of_deformation (A := A)
    (⟨fun z ↦ (φ z : ℝ), continuous_subtype_val.comp φ.continuous⟩ :
      C(ConeCylinder (inflOrbit N X), ℝ)) H
    (fun g x ↦ congrArg Subtype.val (hφG (g : G ⧸ N) x)) (fun x ↦ (φ x).2.1)
    (fun x ↦ (hφ x).symm.trans (Subtype.ext_iff (a2 := (0 : I))))
    (fun t g x ↦ hHG (g : G ⧸ N) t x) hH0 hHA fun x hx ↦ hH 1 x (φ x).2.2 hx

/-! ### The homomorphism of the projection -/

/-- The homology of `X/N` does not depend on the group. -/
def inflEquiv (X : PointedGSpace.{0} G) [ContinuousSMul G X] (q : ℕ) :
    reducedHomology (inflOrbit N X) q ≃+ reducedHomology (orbit N X) q :=
  (homologyModuleEquiv (⟨inflOrbit N X, ptSub (inflOrbit N X)⟩ : GTopPair G) q).trans
    (homologyModuleEquiv (⟨orbit N X, ptSub (orbit N X)⟩ : GTopPair (G ⧸ N)) q).symm

/-- The comparison of the homology of `X/N` as a `G`-space and as a `G/N`-space is natural. -/
theorem inflEquiv_map [ContinuousSMul G X] [ContinuousSMul G Y] (f : X ⟶ Y) (q : ℕ)
    (z : reducedHomology (inflOrbit N X) q) :
    inflEquiv Y q (reducedHomologyMap (inflOrbitMap N f) q z) =
      reducedHomologyMap (orbitMap N f) q (inflEquiv X q z) := by
  refine (AddEquiv.symm_apply_eq
    (homologyModuleEquiv (⟨orbit N Y, ptSub (orbit N Y)⟩ : GTopPair (G ⧸ N)) q)).2 ?_
  refine (homologyModuleEquiv_map (pointPairMap (inflOrbitMap N f)) q z).trans ?_
  refine Eq.trans ?_ (homologyModuleEquiv_map (pointPairMap (orbitMap N f)) q _).symm
  exact congrArg _ (AddEquiv.apply_symm_apply _ _).symm

variable (N) in
/-- **The homomorphism `H̃_q(X) → H̃_q(X/N)`** of the projection. -/
def orbitHom (X : PointedGSpace.{0} G) [ContinuousSMul G X] (q : ℕ) :
    reducedHomology X q →+ reducedHomology (orbit N X) q :=
  (inflEquiv X q).toAddMonoidHom.comp
    (reducedHomologyMap (toInflOrbit N X) q).toAddMonoidHom

/-- The homomorphism `H̃_q(X) → H̃_q(X/N)` is natural. -/
theorem orbitHom_map [ContinuousSMul G X] [ContinuousSMul G Y] (f : X ⟶ Y) (q : ℕ)
    (x : reducedHomology X q) : orbitHom N Y q (reducedHomologyMap f q x) =
      reducedHomologyMap (orbitMap N f) q (orbitHom N X q x) := by
  refine Eq.trans (congrArg (inflEquiv Y q) ?_) (inflEquiv_map f q _)
  exact (reducedHomologyMap_comp f (toInflOrbit N Y) q x).symm.trans
    (reducedHomologyMap_comp (toInflOrbit N X) (inflOrbitMap N f) q x)

/-- The homomorphism `H̃_q(X) → H̃_q(X/N)` is injective if and only if the homomorphism induced by
the projection of `G`-spaces is injective. -/
theorem injective_orbitHom_iff [ContinuousSMul G X] (q : ℕ) :
    Injective (orbitHom N X q) ↔ Injective (reducedHomologyMap (toInflOrbit N X) q) :=
  (inflEquiv X q).injective.of_comp_iff _

/-- The homomorphism `H̃_q(X) → H̃_q(X/N)` is surjective if and only if the homomorphism induced by
the projection of `G`-spaces is surjective. -/
theorem surjective_orbitHom_iff [ContinuousSMul G X] (q : ℕ) :
    Surjective (orbitHom N X q) ↔ Surjective (reducedHomologyMap (toInflOrbit N X) q) :=
  (inflEquiv X q).toEquiv.comp_surjective _

/-- The homomorphisms of the projection are linear for the actions of `G` and `G/N`. -/
theorem orbitHom_smul [ContinuousSMul G X] (q : ℕ) (g : G) (x : reducedHomology X q) :
    orbitHom N X q (MonoidAlgebra.of ℤ G g • x) =
      MonoidAlgebra.of ℤ (G ⧸ N) (g : G ⧸ N) • orbitHom N X q x := by
  refine (congrArg (inflEquiv X q) (map_smul (reducedHomologyMap (toInflOrbit N X) q) _ x)).trans ?_
  refine (AddEquiv.symm_apply_eq
    (homologyModuleEquiv (⟨orbit N X, ptSub (orbit N X)⟩ : GTopPair (G ⧸ N)) q)).2 ?_
  refine (homologyModuleEquiv_smul _ q g _).trans ?_
  refine Eq.trans ?_ (homologyModuleEquiv_smul
    (⟨orbit N X, ptSub (orbit N X)⟩ : GTopPair (G ⧸ N)) q (g : G ⧸ N) _).symm
  exact congrArg _ (AddEquiv.apply_symm_apply _ _).symm

/-! ### Suspensions -/

/-- The map `(ΣX)/N → Σ(X/N)`. -/
def inflSuspHom (X : PointedGSpace.{0} G) :
    inflOrbit N (coneSusp.obj X) ⟶ coneSusp.obj (inflOrbit N X) :=
  inflDesc (coneSusp.map (toInflOrbit N X)) fun n z ↦ by
    obtain ⟨x, t, rfl⟩ := suspPt_surjective z
    exact congrArg (suspPt (inflOrbit N X) · t) (orbitMk_eq_iff.2 ⟨n, rfl⟩)

variable [DiscreteTopology (G ⧸ N)] [LocallyCompactSpace G]

/-- If `H̃_q(X) → H̃_q(X/N)` is injective, then so is the homomorphism of the suspension in degree
`q + 1`. -/
theorem injective_orbitHom_susp [ContinuousSMul G X] (h : isGComplex G X) (q : ℕ)
    (hi : Injective (orbitHom N X q)) : Injective (orbitHom N (coneSusp.obj X) (q + 1)) := by
  rw [injective_orbitHom_iff] at hi ⊢
  let H := integralFixedPointHomology (⊥ : Subgroup G)
  have h₁ : Injective (redMap H q (toInflOrbit N X)) := by
    refine (Injective.of_comp_iff' _ (theoryEquiv (⟨X, ptSub X⟩ : GTopPair G) q).bijective).1 ?_
    exact (congrArg (fun k : _ →+ _ ↦ Injective k)
      (theoryEquiv_comp_reducedHomologyMap (toInflOrbit N X) q)).mpr
        ((theoryEquiv (⟨inflOrbit N X, ptSub (inflOrbit N X)⟩ : GTopPair G) q).injective.comp hi)
  have h₂ : Injective (redMap H ((q : ℤ) + 1) (coneSusp.map (toInflOrbit N X))) := by
    intro a b hab
    refine (suspEquiv H (isGCofibration_ends h) q).injective (h₁ ?_)
    rw [← suspEquiv_map H (isGCofibration_ends h) (isGCofibration_ends_inflOrbit h),
      ← suspEquiv_map H (isGCofibration_ends h) (isGCofibration_ends_inflOrbit h), hab]
  intro a b hab
  refine (theoryEquiv (⟨coneSusp.obj X, ptSub (coneSusp.obj X)⟩ : GTopPair G) (q + 1)).injective
    (h₂ ?_)
  have h₃ (a : reducedHomology (coneSusp.obj X) (q + 1)) :
      redMap H ((q : ℤ) + 1) (coneSusp.map (toInflOrbit N X))
        (theoryEquiv (⟨coneSusp.obj X, ptSub (coneSusp.obj X)⟩ : GTopPair G) (q + 1) a) =
          theoryEquiv (⟨coneSusp.obj (inflOrbit N X), ptSub (coneSusp.obj (inflOrbit N X))⟩ :
            GTopPair G) (q + 1) (reducedHomologyMap (inflSuspHom X) (q + 1)
              (reducedHomologyMap (toInflOrbit N (coneSusp.obj X)) (q + 1) a)) :=
    (theoryEquiv_map (pointPairMap (coneSusp.map (toInflOrbit N X))) (q + 1) a).symm.trans
      (congrArg _ (reducedHomologyMap_comp (toInflOrbit N (coneSusp.obj X)) (inflSuspHom X)
        (q + 1) a))
  exact (h₃ a).trans ((congrArg _ (congrArg _ hab)).trans (h₃ b).symm)

omit [IsTopologicalGroup G] [DiscreteTopology (G ⧸ N)] [LocallyCompactSpace G] in
/-- The map `(ΣX)/N → Σ(X/N)` has a section. -/
theorem exists_inflSuspHom_section [ContinuousSMul G X] :
    ∃ l : coneSusp.obj (inflOrbit N X) ⟶ inflOrbit N (coneSusp.obj X),
      l ≫ inflSuspHom X = 𝟙 _ := by
  let f := constHom X (point G)
  let l : coneSusp.obj (inflOrbit N X) ⟶ inflOrbit N (coneSusp.obj X) :=
    coneDesc _ (fun z t ↦ (map (inflOrbitMap N (conePointHom f t))).1 z)
    (constHom (point G) _)
    ((isOpenQuotientMap_orbitMk (N := N) (X := X)).prodMap IsOpenQuotientMap.id
      |>.isQuotientMap.continuous_iff.2 (continuous_orbitMk.comp (continuous_conePoint f)))
    (fun g z t ↦ (map (inflOrbitMap N (conePointHom f t))).1.map_smul g z)
    (fun z ↦ by
      obtain ⟨x, rfl⟩ := orbitMk_surjective (N := N) (X := X) z
      exact congrArg (orbitMk N) (conePoint_zero f x))
    (fun t ↦ (map (inflOrbitMap N (conePointHom f t))).2)
    (fun z ↦ by
      obtain ⟨x, rfl⟩ := orbitMk_surjective (N := N) (X := X) z
      exact congrArg (orbitMk N) ((conePoint_one f x).trans (map (coneIncl f)).2))
  refine ⟨l, cone_hom_ext _ (fun u t ↦ ?_) fun u ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := orbitMk_surjective (N := N) (X := X) u
    rfl
  · obtain rfl : u = (point G).pt := Subsingleton.elim (α := point.{0} G) _ _
    exact (congrArg (map (l ≫ inflSuspHom X)).1
      (map (coneIncl (constHom (inflOrbit N X) (point G)))).2).trans
        ((map (l ≫ inflSuspHom X)).2.trans
          (map (coneIncl (constHom (inflOrbit N X) (point G)))).2.symm)

/-- If `H̃_{q+1}(ΣX) → H̃_{q+1}((ΣX)/N)` is surjective, then so is `H̃_q(X) → H̃_q(X/N)`. -/
theorem surjective_orbitHom_of_susp [ContinuousSMul G X] (h : isGComplex G X) (q : ℕ)
    (hs : Surjective (orbitHom N (coneSusp.obj X) (q + 1))) : Surjective (orbitHom N X q) := by
  rw [surjective_orbitHom_iff] at hs ⊢
  let H := integralFixedPointHomology (⊥ : Subgroup G)
  let hc := isGCofibration_ends h
  let hc' := isGCofibration_ends_inflOrbit (N := N) h
  let tX := theoryEquiv (⟨X, ptSub X⟩ : GTopPair G) q
  let tR := theoryEquiv (⟨inflOrbit N X, ptSub (inflOrbit N X)⟩ : GTopPair G) q
  let tS := theoryEquiv (⟨coneSusp.obj X, ptSub (coneSusp.obj X)⟩ : GTopPair G) (q + 1)
  let tQ := theoryEquiv (⟨inflOrbit N (coneSusp.obj X), ptSub (inflOrbit N (coneSusp.obj X))⟩ :
    GTopPair G) (q + 1)
  obtain ⟨l, hl⟩ := exists_inflSuspHom_section (N := N) (X := X)
  intro y
  obtain ⟨w, hw⟩ := (suspEquiv H hc' q).surjective (tR y)
  obtain ⟨z, hz⟩ := hs (tQ.symm (redMap H ((q : ℤ) + 1) l w))
  have h₁ : redMap H ((q : ℤ) + 1) (toInflOrbit N (coneSusp.obj X)) (tS z) =
      redMap H ((q : ℤ) + 1) l w :=
    (theoryEquiv_map (pointPairMap (toInflOrbit N (coneSusp.obj X))) (q + 1) z).symm.trans
      ((congrArg tQ hz).trans (tQ.apply_symm_apply _))
  have h₂ : redMap H ((q : ℤ) + 1) (coneSusp.map (toInflOrbit N X)) (tS z) = w := by
    refine (redMap_comp H ((q : ℤ) + 1) (toInflOrbit N (coneSusp.obj X)) (inflSuspHom X)
      (tS z)).trans ?_
    rw [h₁, ← redMap_comp, hl, redMap_id]
  have h₃ := suspEquiv_map H hc hc' (toInflOrbit N X) q (tS z)
  rw [h₂, hw] at h₃
  refine ⟨tX.symm (suspEquiv H hc q (tS z)), tR.injective ?_⟩
  refine (theoryEquiv_map (pointPairMap (toInflOrbit N X)) q _).trans (Eq.trans ?_ h₃.symm)
  exact congrArg _ (tX.apply_symm_apply _)

/-- If `H̃_q(X) → H̃_q(X/N)` is injective, then so is `H̃_{q+n}(ΣⁿX) → H̃_{q+n}((ΣⁿX)/N)`. -/
theorem injective_orbitHom_iterSusp [ContinuousSMul G X] {q : ℕ}
    (hi : Injective (orbitHom N X q)) (hK : ∀ n, isGComplex G (iterSusp n X))
    (hc : ∀ n, ContinuousSMul G (iterSusp n X)) :
    ∀ n, Injective (orbitHom N (iterSusp n X) (q + n))
  | 0 => hi
  | n + 1 => injective_orbitHom_susp (X := iterSusp n X) (hK n) (q + n)
      (injective_orbitHom_iterSusp hi hK hc n)

/-! ### Mapping cones -/

/-- The map `C(f)/N → C(f/N)`. -/
def inflConeHom (f : X ⟶ Y) : inflOrbit N (cone f) ⟶ cone (inflOrbitMap N f) :=
  inflDesc (coneMap f (inflOrbitMap N f) (toInflOrbit N X) (toInflOrbit N Y) rfl) fun n z ↦ by
    obtain ⟨y, rfl⟩ | ⟨x, t, -, rfl⟩ := cone_cases z
    · exact congrArg (map (coneIncl (inflOrbitMap N f))).1
        (orbitMk_eq_iff (N := N) (x := (n : G) • y) (y := y) |>.2 ⟨n, rfl⟩)
    · exact congrArg (conePoint (inflOrbitMap N f) · t)
        (orbitMk_eq_iff (N := N) (x := (n : G) • x) (y := x) |>.2 ⟨n, rfl⟩)

omit [IsTopologicalGroup G] [DiscreteTopology (G ⧸ N)] [LocallyCompactSpace G] in
/-- The map `C(f)/N → C(f/N)` has a section. -/
theorem exists_inflConeHom_section [ContinuousSMul G X] (f : X ⟶ Y) :
    ∃ l : cone (inflOrbitMap N f) ⟶ inflOrbit N (cone f), l ≫ inflConeHom f = 𝟙 _ := by
  refine ⟨coneDesc (inflOrbitMap N f) (fun z t ↦ (map (inflOrbitMap N (conePointHom f t))).1 z)
    (inflOrbitMap N (coneIncl f))
    ((isOpenQuotientMap_orbitMk (N := N) (X := X)).prodMap IsOpenQuotientMap.id
      |>.isQuotientMap.continuous_iff.2 (continuous_orbitMk.comp (continuous_conePoint f)))
    (fun g z t ↦ (map (inflOrbitMap N (conePointHom f t))).1.map_smul g z)
    (fun z ↦ by
      obtain ⟨x, rfl⟩ := orbitMk_surjective (N := N) (X := X) z
      exact congrArg (orbitMk N) (conePoint_zero f x))
    (fun t ↦ (map (inflOrbitMap N (conePointHom f t))).2)
    (fun z ↦ by
      obtain ⟨x, rfl⟩ := orbitMk_surjective (N := N) (X := X) z
      exact congrArg (orbitMk N) (conePoint_one f x)), cone_hom_ext _ (fun u t ↦ ?_) fun u ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := orbitMk_surjective (N := N) (X := X) u
    rfl
  · obtain ⟨y, rfl⟩ := orbitMk_surjective (N := N) (X := Y) u
    rfl

/-- **Comparison of the exact sequences**: let `f : V → X` induce a surjection
`H̃_n(V) → H̃_n(X)`. If `H̃_n(V) → H̃_n(V/N)` is injective, `H̃_{n+1}(C(f)) → H̃_{n+1}(C(f)/N)`
surjective and `H̃_n(X/N) = 0`, then `H̃_n(X) = 0`. -/
theorem subsingleton_reducedHomology_of_orbit [ContinuousSMul G X] [ContinuousSMul G Y]
    (hX : isGComplex G X) (f : X ⟶ Y) [ContinuousSMul G (cone f)] (n : ℕ)
    (hf : Surjective (reducedHomologyMap f n)) (hi : Injective (orbitHom N X n))
    (hs : Surjective (orbitHom N (cone f) (n + 1)))
    (h0 : Subsingleton (reducedHomology (orbit N Y) n)) : Subsingleton (reducedHomology Y n) := by
  refine subsingleton_of_forall_eq 0 fun y ↦ ?_
  obtain ⟨x, rfl⟩ := hf y
  have : ContinuousSMul G (cone (inflOrbitMap N f)) := continuousSMul_cone _
  let H := integralFixedPointHomology (⊥ : Subgroup G)
  let hc := isGCofibration_ends hX
  let hc' := isGCofibration_ends_inflOrbit (N := N) hX
  let tX := theoryEquiv (⟨X, ptSub X⟩ : GTopPair G) n
  let tY := theoryEquiv (⟨Y, ptSub Y⟩ : GTopPair G) n
  have hY : Subsingleton (red H n (inflOrbit N Y)) :=
    ((theoryEquiv (⟨inflOrbit N Y, ptSub (inflOrbit N Y)⟩ : GTopPair G) n).symm.trans
      (inflEquiv Y n)).injective.subsingleton
  obtain ⟨w, hw⟩ := (exact_coneBoundary_map H (inflOrbitMap N f) hc' n
    (redMap H n (toInflOrbit N X) (tX x))).1 (Subsingleton.elim _ _)
  obtain ⟨l, hl⟩ := exists_inflConeHom_section (N := N) f
  let tR := theoryEquiv (⟨inflOrbit N (cone f), ptSub (inflOrbit N (cone f))⟩ : GTopPair G) (n + 1)
  let tC := theoryEquiv (⟨cone f, ptSub (cone f)⟩ : GTopPair G) (n + 1)
  obtain ⟨z, hz⟩ := (surjective_orbitHom_iff (N := N) (X := cone f) (n + 1)).1 hs
    (tR.symm (redMap H ((n : ℤ) + 1) l w))
  have hz' : redMap H ((n : ℤ) + 1) (coneMap f (inflOrbitMap N f) (toInflOrbit N X)
      (toInflOrbit N Y) rfl) (tC z) = w := by
    have h₁ : redMap H ((n : ℤ) + 1) (toInflOrbit N (cone f)) (tC z) =
        redMap H ((n : ℤ) + 1) l w :=
      (theoryEquiv_map (pointPairMap (toInflOrbit N (cone f))) (n + 1) z).symm.trans
        ((congrArg tR hz).trans (tR.apply_symm_apply _))
    refine (redMap_comp H ((n : ℤ) + 1) (toInflOrbit N (cone f)) (inflConeHom f) (tC z)).trans ?_
    rw [h₁, ← redMap_comp, hl, redMap_id]
  have h₂ := coneBoundary_naturality H f hc hc' (f' := inflOrbitMap N f)
    (toInflOrbit N X) (toInflOrbit N Y) rfl n (tC z)
  rw [hz', hw] at h₂
  have h₃ : x = tX.symm (coneBoundary H f hc n (tC z)) := by
    refine (injective_orbitHom_iff (N := N) (X := X) n).1 hi ?_
    refine (theoryEquiv (⟨inflOrbit N X, ptSub (inflOrbit N X)⟩ : GTopPair G) n).injective ?_
    refine (theoryEquiv_map (pointPairMap (toInflOrbit N X)) n x).trans (h₂.trans ?_)
    refine Eq.trans ?_ (theoryEquiv_map (pointPairMap (toInflOrbit N X)) n _).symm
    exact congrArg _ (tX.apply_symm_apply _).symm
  refine tY.injective ((theoryEquiv_map (pointPairMap f) n x).trans (Eq.trans ?_ tY.map_zero.symm))
  refine (congrArg _ ((congrArg tX h₃).trans (tX.apply_symm_apply _))).trans ?_
  exact (exact_coneBoundary_map H f hc n _).2 ⟨tC z, rfl⟩

end Action

end TopComb.PointedGSpace
