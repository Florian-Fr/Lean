module

public import TopComb.EquivariantHomotopy.RepresentationHomotopyGroups.MapSquares

/-!
# The exact homotopy sequence for the classes of pointed squares

Let `h : B → Y` be a map and `b ∈ B`. The set `π_{n+1}(h, b)` of homotopy classes of commutative
squares of pointed maps `Sⁿ → B`, `Dⁿ⁺¹ → Y` (`TopComb.SquareHomotopySet`) is in bijection with the
relative homotopy group of the mapping cylinder of `h` and the copy of `B` in it
(`TopComb.mapSquareEquiv`). This gives the group structure of `π_q(h, b)`, `q ≥ 2`, which is abelian
for `q ≥ 3`, and the exact homotopy sequence

`… → π_q(B, b) → π_q(Y, h b) → π_q(h, b) → π_{q-1}(B, b) → π_{q-1}(Y, h b)`,

see T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, II.2, p. 105. The maps of the sequence
have the usual description: the element of `π_q(Y, h b)` which is represented by
`γ : (Iᵠ, ∂Iᵠ) → (Y, h b)` goes to the class of the square `(b, γ)`
(`TopComb.squareOfTarget_mk`), and a square `(a, c)` for which `a` is constant on all faces of the
cube except `0 × I^{q-1}` goes to the restriction of `a` to this face
(`TopComb.squareToSource_mk`).
-/

@[expose] public section

noncomputable section

open Set TauCeti unitInterval
open scoped Topology.Homotopy

universe u v

namespace TopComb

variable {B : Type u} {Y : Type v} [TopologicalSpace B] [TopologicalSpace Y] {h : C(B, Y)} {b : B}
  {n : ℕ}

/-! ### Relative cubes in the mapping cylinder -/

/-- A map `Dⁿ⁺¹ → Z_h` which sends the boundary into `B` and all faces except `0 × Iⁿ` to the base
point. -/
structure IsCylinderBoxMap (b : B) (g : C(CubeDisk (n + 1), MappingCylinder h)) : Prop where
  /-- The boundary is mapped to the copy of `B`. -/
  boundary : ∀ x : CubeDisk.boundary (n + 1), g x ∈ range (MappingCylinder.incl h)
  /-- All faces except `0 × Iⁿ` are mapped to the base point. -/
  openBox : ∀ x ∈ CubeDisk.openBox n, g x = MappingCylinder.incl h b

theorem IsCylinderBoxMap.isCylinderMap {g : C(CubeDisk (n + 1), MappingCylinder h)}
    (hg : IsCylinderBoxMap b g) : IsCylinderMap b g :=
  ⟨hg.boundary, hg.openBox _ (CubeDisk.corner_mem_openBox n)⟩

theorem range_cylinderPair_map :
    range (cylinderPair h b).pair.map = range (MappingCylinder.incl h) :=
  TopPair.range_ofSubset_map (X := TopCat.of (MappingCylinder h))

theorem isCylinderBoxMap_iff_mem (g : C(CubeDisk (n + 1), MappingCylinder h)) :
    IsCylinderBoxMap b g ↔
      g.comp (closedBallHomeomorphProd n).symm ∈ RelGenLoop (Fin n) (cylinderPair h b) := by
  let e := closedBallHomeomorphProd n
  have he : ∀ z, e (e.symm z) = z := e.apply_symm_apply
  refine Iff.trans (Iff.intro (fun hg ↦ ?_) fun hg ↦ ?_) RelGenLoop.mem_iff.symm
  · refine ⟨fun t ↦ ?_, fun s t hst ↦ ?_⟩
    · rw [range_cylinderPair_map]
      refine hg.boundary ⟨e.symm (0, t), (CubeDisk.mem_boundary_iff_prodBoundary _).2 ?_⟩
      exact mem_of_eq_of_mem (he _) (Cube.mk_zero_mem_prodBoundary t)
    · refine hg.openBox (e.symm (s, t)) ?_
      change (e (e.symm (s, t))).1 = 1 ∨ (e (e.symm (s, t))).2 ∈ _
      rwa [he]
  · refine ⟨fun x ↦ ?_, fun x hx ↦ ?_⟩
    · have h1 : g (e.symm (e x)) = g x := congrArg g (e.symm_apply_apply _)
      rcases Cube.mem_prodBoundary_iff.1 ((CubeDisk.mem_boundary_iff_prodBoundary _).1 x.2)
        with (h0 | h0) | h0
      · have h2 := hg.1 (e x).2
        rw [range_cylinderPair_map] at h2
        rw [← h1]
        have h3 : e x = (0, (e x).2) := Prod.ext h0 rfl
        rw [h3]
        exact h2
      · exact ⟨b, (hg.2 (e x).1 (e x).2 (.inl h0)).symm.trans h1⟩
      · exact ⟨b, (hg.2 (e x).1 (e x).2 (.inr h0)).symm.trans h1⟩
    · exact (congrArg g (e.symm_apply_apply x)).symm.trans (hg.2 (e x).1 (e x).2 hx)

/-- The map `Dⁿ⁺¹ → Z_h` which belongs to a relative cube of the pair `(Z_h, B)`. -/
def cylinderMapOfLoop (p : RelGenLoop (Fin n) (cylinderPair h b)) :
    C(CubeDisk (n + 1), MappingCylinder h) := p.1.comp (closedBallHomeomorphProd n)

theorem isCylinderBoxMap_cylinderMapOfLoop (p : RelGenLoop (Fin n) (cylinderPair h b)) :
    IsCylinderBoxMap b (cylinderMapOfLoop p) := by
  refine (isCylinderBoxMap_iff_mem _).2 ?_
  have h1 : (cylinderMapOfLoop p).comp (closedBallHomeomorphProd n).symm = p.1 :=
    ContinuousMap.ext fun z ↦ congrArg p.1 ((closedBallHomeomorphProd n).apply_symm_apply z)
  rw [h1]
  exact p.2

/-- The relative cube of the pair `(Z_h, B)` which belongs to a map `Dⁿ⁺¹ → Z_h`. -/
def loopOfCylinderMap (g : C(CubeDisk (n + 1), MappingCylinder h)) (hg : IsCylinderBoxMap b g) :
    RelGenLoop (Fin n) (cylinderPair h b) :=
  ⟨g.comp (closedBallHomeomorphProd n).symm, (isCylinderBoxMap_iff_mem g).1 hg⟩

theorem cylinderMapOfLoop_loopOfCylinderMap (g : C(CubeDisk (n + 1), MappingCylinder h))
    (hg : IsCylinderBoxMap b g) : cylinderMapOfLoop (loopOfCylinderMap g hg) = g :=
  ContinuousMap.ext fun x ↦ congrArg g ((closedBallHomeomorphProd n).symm_apply_apply x)

theorem loopOfCylinderMap_cylinderMapOfLoop (p : RelGenLoop (Fin n) (cylinderPair h b)) :
    loopOfCylinderMap (cylinderMapOfLoop p) (isCylinderBoxMap_cylinderMapOfLoop p) = p :=
  Subtype.ext (ContinuousMap.ext fun z ↦
    congrArg p.1 ((closedBallHomeomorphProd n).apply_symm_apply z))

theorem homotopic_loopOfCylinderMap (H : C(I × CubeDisk (n + 1), MappingCylinder h))
    (hH : ∀ t, IsCylinderBoxMap b (H.comp ⟨fun x ↦ (t, x), by fun_prop⟩))
    {g g' : C(CubeDisk (n + 1), MappingCylinder h)} (hg : IsCylinderBoxMap b g)
    (hg' : IsCylinderBoxMap b g') (h0 : ∀ x, H (0, x) = g x) (h1 : ∀ x, H (1, x) = g' x) :
    RelGenLoop.Homotopic (loopOfCylinderMap g hg) (loopOfCylinderMap g' hg') := by
  refine RelGenLoop.homotopic_iff.2 ⟨{
    toContinuousMap := H.comp ⟨fun q ↦ (q.1, (closedBallHomeomorphProd n).symm q.2), by fun_prop⟩
    map_zero_left := fun z ↦ h0 _
    map_one_left := fun z ↦ h1 _
    prop' := fun t ↦ (isCylinderBoxMap_iff_mem _).1 (hH t) }⟩

/-! ### The bijection -/

theorem squareOfCylinderMap_eq (g : C(CubeDisk (n + 1), MappingCylinder h))
    (hg : IsCylinderMap b g) {s : PointedSquare h b (n + 1)}
    (h1 : ∀ x : CubeDisk.boundary (n + 1), g x = MappingCylinder.incl h (s.1.1 x))
    (h2 : ∀ x, MappingCylinder.proj h (g x) = s.1.2 x) : squareOfCylinderMap g hg = s :=
  Subtype.ext (Prod.ext (ContinuousMap.ext fun x ↦
    (MappingCylinder.isClosedEmbedding_incl (f := h)).injective
      ((incl_squareOfCylinderMap g hg x).trans (h1 x))) (ContinuousMap.ext h2))

/-- The class of the square which belongs to a relative cube. -/
def squareClassOfLoop (p : RelGenLoop (Fin n) (cylinderPair h b)) :
    SquareHomotopySet h b (n + 1) :=
  Quotient.mk _ (squareOfCylinderMap (cylinderMapOfLoop p)
    (isCylinderBoxMap_cylinderMapOfLoop p).isCylinderMap)

theorem squareClassOfLoop_eq_of_homotopic (p q : RelGenLoop (Fin n) (cylinderPair h b))
    (hpq : RelGenLoop.Homotopic p q) : squareClassOfLoop p = squareClassOfLoop q := by
  obtain ⟨H⟩ := RelGenLoop.homotopic_iff.1 hpq
  refine Quotient.sound (joined_squareOfCylinderMap
    (H.toContinuousMap.comp ⟨fun r ↦ (r.1, closedBallHomeomorphProd n r.2), by fun_prop⟩)
    (fun t ↦ ?_) _ _
      (fun x ↦ H.map_zero_left _) fun x ↦ H.map_one_left _)
  exact (isCylinderBoxMap_cylinderMapOfLoop ⟨_, H.prop' t⟩).isCylinderMap

/-- **The map from the homotopy group `π_{n+1}(h, b)`**, defined by the mapping cylinder, to the
homotopy classes of pointed squares. -/
def mapToSquare : MapHomotopyGroup (Fin n) h b → SquareHomotopySet h b (n + 1) :=
  RelHomotopyGroup.lift squareClassOfLoop squareClassOfLoop_eq_of_homotopic

theorem mapToSquare_mk (p : RelGenLoop (Fin n) (cylinderPair h b)) :
    mapToSquare (RelHomotopyGroup.mk p) = squareClassOfLoop p := RelHomotopyGroup.lift_mk _ _ p

theorem bijective_mapToSquare :
    Function.Bijective (mapToSquare (h := h) (b := b) (n := n)) := by
  obtain ⟨T, hT0, hTb, hTJ, hTc, hT1⟩ := exists_cubeDisk_deformation n
  let T₁ : C(CubeDisk (n + 1), CubeDisk (n + 1)) := T.comp ⟨fun x ↦ (1, x), by fun_prop⟩
  -- Composition with the end of the deformation makes a pointed map of pairs a relative cube.
  have hbox : ∀ g : C(CubeDisk (n + 1), MappingCylinder h), IsCylinderMap b g →
      IsCylinderBoxMap b (g.comp T₁) := fun g hg ↦
    ⟨fun x ↦ hg.boundary ⟨_, hTb 1 x x.2⟩, fun x hx ↦ (congrArg g (hT1 x hx)).trans hg.corner⟩
  constructor
  · intro c d hcd
    obtain ⟨p, rfl⟩ := RelHomotopyGroup.mk_surjective c
    obtain ⟨q, rfl⟩ := RelHomotopyGroup.mk_surjective d
    rw [mapToSquare_mk, mapToSquare_mk] at hcd
    obtain ⟨H, hH, hH0, hH1⟩ := exists_cylinderHomotopy
      (isCylinderBoxMap_cylinderMapOfLoop p).isCylinderMap
      (isCylinderBoxMap_cylinderMapOfLoop q).isCylinderMap (Quotient.exact hcd)
    -- A relative cube is homotopic to its composition with the end of the deformation.
    have hT : ∀ r : RelGenLoop (Fin n) (cylinderPair h b), RelGenLoop.Homotopic r
        (loopOfCylinderMap ((cylinderMapOfLoop r).comp T₁)
          (hbox _ (isCylinderBoxMap_cylinderMapOfLoop r).isCylinderMap)) := fun r ↦ by
      have hr := isCylinderBoxMap_cylinderMapOfLoop r
      have h1 := homotopic_loopOfCylinderMap ((cylinderMapOfLoop r).comp T)
        (fun t ↦ ⟨fun x ↦ hr.boundary ⟨_, hTb t x x.2⟩, fun x hx ↦ hr.openBox _ (hTJ t x hx)⟩)
        hr (hbox _ hr.isCylinderMap) (fun x ↦ congrArg (cylinderMapOfLoop r) (hT0 x)) fun _ ↦ rfl
      rwa [loopOfCylinderMap_cylinderMapOfLoop] at h1
    refine RelHomotopyGroup.mk_eq_mk.2 ((hT p).trans (RelGenLoop.Homotopic.trans ?_ (hT q).symm))
    exact homotopic_loopOfCylinderMap (H.comp ⟨fun r ↦ (r.1, T₁ r.2), by fun_prop⟩)
      (fun t ↦ hbox _ (hH t)) _ _ (fun x ↦ hH0 _) fun x ↦ hH1 _
  · rintro ⟨s⟩
    obtain ⟨g, hg, -, hj⟩ := exists_cylinderMap_of_square s
    refine ⟨RelHomotopyGroup.mk (loopOfCylinderMap _ (hbox g hg)), (mapToSquare_mk _).trans
      (Quotient.sound (Joined.trans (Joined.symm ?_) hj.symm))⟩
    refine joined_squareOfCylinderMap (g.comp T) (fun t ↦ ⟨fun x ↦ hg.boundary ⟨_, hTb t x x.2⟩,
      (congrArg g (hTc t)).trans hg.corner⟩) hg _ (fun x ↦ congrArg g (hT0 x)) fun x ↦ ?_
    exact congrArg (fun k : C(CubeDisk (n + 1), MappingCylinder h) ↦ k x)
      (cylinderMapOfLoop_loopOfCylinderMap _ (hbox g hg)).symm

variable (h b n) in
/-- **The two descriptions of the homotopy set `π_{n+1}(h, b)` of a map** `h : B → Y` agree: the
relative homotopy group of the mapping cylinder and the copy of `B` in it, and the homotopy classes
of the pointed squares II(2.2). -/
def mapSquareEquiv : MapHomotopyGroup (Fin n) h b ≃ SquareHomotopySet h b (n + 1) :=
  Equiv.ofBijective _ bijective_mapToSquare

theorem mapSquareEquiv_mk (p : RelGenLoop (Fin n) (cylinderPair h b)) :
    mapSquareEquiv h b n (RelHomotopyGroup.mk p) = squareClassOfLoop p := mapToSquare_mk p

namespace SquareHomotopySet

/-- The square of the constant maps. -/
def constSquare (n : ℕ) (h : C(B, Y)) (b : B) : PointedSquare h b (n + 1) :=
  ⟨(.const _ b, .const _ (h b)), fun _ ↦ rfl, rfl⟩

/-- The base point of `π_{n+1}(h, b)` is the class of the constant square. -/
instance : Inhabited (SquareHomotopySet h b (n + 1)) := ⟨Quotient.mk _ (constSquare n h b)⟩

theorem default_eq :
    (default : SquareHomotopySet h b (n + 1)) = Quotient.mk _ (constSquare n h b) := rfl

/-- **`π_q(h, b)` is a group for `q ≥ 2`.** The product is the addition of relative cubes of the
mapping cylinder. -/
instance group : Group (SquareHomotopySet h b (n + 2)) := (mapSquareEquiv h b (n + 1)).symm.group

variable (h b n) in
/-- The bijection with the relative homotopy group of the mapping cylinder as an isomorphism. -/
def mulEquiv : MapHomotopyGroup (Fin (n + 1)) h b ≃* SquareHomotopySet h b (n + 2) :=
  (mapSquareEquiv h b (n + 1)).symm.mulEquiv.symm

@[simp]
theorem mulEquiv_apply (c : MapHomotopyGroup (Fin (n + 1)) h b) :
    mulEquiv h b n c = mapSquareEquiv h b (n + 1) c := rfl

/-- **`π_q(h, b)` is an abelian group for `q ≥ 3`.** -/
instance commGroup : CommGroup (SquareHomotopySet h b (n + 3)) where
  mul_comm a b' := (mulEquiv h b (n + 1)).symm.injective <| by rw [map_mul, map_mul, mul_comm]

end SquareHomotopySet

theorem mapSquareEquiv_default : mapSquareEquiv h b n default = default := by
  have h1 : ∀ x, cylinderMapOfLoop (RelGenLoop.const : RelGenLoop (Fin n) (cylinderPair h b)) x =
      MappingCylinder.incl h b := fun x ↦ RelGenLoop.const_apply (X := cylinderPair h b) _
  exact (mapSquareEquiv_mk RelGenLoop.const).trans (congrArg (Quotient.mk _)
    (squareOfCylinderMap_eq _ _ (fun x ↦ h1 x) fun x ↦
      (congrArg _ (h1 x)).trans (MapHomotopyGroup.proj_incl b)))

/-- The neutral element of `π_q(h, b)` is the class of the constant square. -/
theorem SquareHomotopySet.one_eq_default :
    (1 : SquareHomotopySet h b (n + 2)) = default := by
  rw [← map_one (SquareHomotopySet.mulEquiv h b n), MapHomotopyGroup.one_eq_default]
  exact mapSquareEquiv_default

/-! ### The maps of the sequence -/

/-- The square `(b, γ)` which belongs to a map `γ : (Iⁿ⁺¹, ∂Iⁿ⁺¹) → (Y, h b)`; the cube `Dⁿ⁺¹` with
the coordinates in `[-1, 1]` is identified with `Iⁿ⁺¹` by `x ↦ (x + 1) / 2`. -/
def squareOfLoop (γ : Ω^ (Fin (n + 1)) Y (h b)) : PointedSquare h b (n + 1) :=
  ⟨(.const _ b, γ.1.comp (cubeHomeomorphClosedBall (Fin (n + 1))).symm), fun x ↦
    γ.2 _ (by
      have h1 := (norm_cubeHomeomorphClosedBall_eq_one_iff
        ((cubeHomeomorphClosedBall (Fin (n + 1))).symm x.1)).1
      rw [Homeomorph.apply_symm_apply] at h1
      exact h1 x.2), rfl⟩

@[simp]
theorem squareOfLoop_snd (γ : Ω^ (Fin (n + 1)) Y (h b)) (x : CubeDisk (n + 1)) :
    (squareOfLoop γ).1.2 x = γ ((cubeHomeomorphClosedBall (Fin (n + 1))).symm x) := rfl

variable (h b n) in
/-- The map `π_{n+1}(Y, h b) → π_{n+1}(h, b)` of the exact homotopy sequence; see
`TopComb.squareOfTarget_mk` for its description by representatives. -/
def squareOfTarget (c : HomotopyGroup (Fin (n + 1)) Y (h b)) : SquareHomotopySet h b (n + 1) :=
  mapSquareEquiv h b n (MapHomotopyGroup.ofTarget (HomotopyGroup.congrEquiv (finSuccEquiv n) c))

variable (h b n) in
/-- The map `π_{n+1}(h, b) → π_n(B, b)` of the exact homotopy sequence; see
`TopComb.squareToSource_mk` for its description by representatives. -/
def squareToSource (c : SquareHomotopySet h b (n + 1)) : HomotopyGroup (Fin n) B b :=
  MapHomotopyGroup.toSource ((mapSquareEquiv h b n).symm c)

theorem cylinderMapOfLoop_ofGenLoop
    (δ : Ω^ (Option (Fin n)) (MappingCylinder h) (MappingCylinder.incl h b))
    (x : CubeDisk (n + 1)) :
    cylinderMapOfLoop (RelGenLoop.ofGenLoop (X := cylinderPair h b) δ) x =
      δ ((piOptionEquivProdHomeomorph fun _ ↦ I).symm (closedBallHomeomorphProd n x)) :=
  RelGenLoop.ofGenLoop_apply (X := cylinderPair h b) δ _

/-- **The map `π_{n+1}(Y, h b) → π_{n+1}(h, b)` sends the class of `γ` to the class of the square
`(b, γ)`.** -/
theorem squareOfTarget_mk (γ : Ω^ (Fin (n + 1)) Y (h b)) :
    squareOfTarget h b n ⟦γ⟧ = Quotient.mk _ (squareOfLoop γ) := by
  let γ' : Ω^ (Option (Fin n)) Y (h b) := GenLoop.congr (h b) (finSuccEquiv n) γ
  obtain ⟨z, hz⟩ := MapHomotopyGroup.bijective_targetMap.surjective
    (⟦γ'⟧ : HomotopyGroup (Option (Fin n)) Y (h b))
  induction z using Quotient.inductionOn with | h δ => ?_
  let e := closedBallHomeomorphProd n
  let j : C(CubeDisk (n + 1), Option (Fin n) → I) :=
    ⟨fun x ↦ (piOptionEquivProdHomeomorph fun _ ↦ I).symm (e x), by fun_prop⟩
  have hj : ∀ x ∈ CubeDisk.boundary (n + 1), j x ∈ Cube.boundary (Option (Fin n)) := fun x hx ↦
    piOptionEquivProdHomeomorph_symm_mem_boundary ((CubeDisk.mem_boundary_iff_prodBoundary x).1 hx)
  have hjγ : ∀ x, γ' (j x) = γ ((cubeHomeomorphClosedBall (Fin (n + 1))).symm x) := fun x ↦ by
    refine (GenLoop.congr_apply _ _ _).trans (congrArg γ (funext fun i ↦ ?_))
    have h0 := piOptionEquivProdHomeomorph_symm_apply_none (fun _ : Option (Fin n) ↦ I) (e x)
    have h1 := piOptionEquivProdHomeomorph_symm_apply_some (fun _ : Option (Fin n) ↦ I) (e x)
    have h2 : e x = _ := closedBallHomeomorphProd_apply x
    refine Fin.cases ?_ (fun i ↦ ?_) i
    · exact h0.trans (congrArg Prod.fst h2)
    · exact (h1 i).trans (congrFun (congrArg Prod.snd h2) i)
  obtain ⟨H⟩ : GenLoop.Homotopic (GenLoop.map (X := MappingCylinder h) (MappingCylinder.proj h)
    (MapHomotopyGroup.proj_incl b) δ) γ' := Quotient.exact hz
  have h1 : squareOfTarget h b n ⟦γ⟧ =
      mapSquareEquiv h b n (RelHomotopyGroup.mk (RelGenLoop.ofGenLoop δ)) := by
    refine congrArg (mapSquareEquiv h b n) ?_
    refine (congrArg MapHomotopyGroup.ofTarget ((HomotopyGroup.congrEquiv_mk _ _).trans
      hz.symm)).trans ((MapHomotopyGroup.ofTarget_targetMap _).trans ?_)
    exact RelHomotopyGroup.ofHomotopyGroup_mk (X := cylinderPair h b) δ
  refine h1.trans ((mapSquareEquiv_mk _).trans
    (Quotient.sound ((PointedSquare.joined_iff _ _).2
      ⟨.const _ b, H.toContinuousMap.comp ⟨fun p ↦ (p.1, j p.2), by fun_prop⟩, fun t x ↦ ?_,
        fun _ ↦ rfl, fun x ↦ ?_, fun _ ↦ rfl, fun x ↦ ?_, fun x ↦ ?_⟩)))
  · exact (H.eq_fst t (hj x x.2)).trans ((GenLoop.map _ _ δ).2 _ (hj x x.2))
  · refine (MappingCylinder.isClosedEmbedding_incl (f := h)).injective ?_
    refine Eq.trans ?_ (incl_squareOfCylinderMap _ _ x).symm
    exact ((cylinderMapOfLoop_ofGenLoop δ x).trans (δ.2 _ (hj x x.2))).symm
  · refine (H.apply_zero _).trans ((GenLoop.map_apply _ _ _ _).trans ?_)
    exact congrArg (MappingCylinder.proj h) (cylinderMapOfLoop_ofGenLoop δ x).symm
  · exact (H.apply_one _).trans (hjγ x)

/-- The restriction of `a : Sⁿ → B` to the face `0 × Iⁿ` for a square `(a, c)` such that `a` is
constant on the other faces of the cube. -/
def faceOfSquare (s : PointedSquare h b (n + 1))
    (hs : ∀ x : CubeDisk.boundary (n + 1), x.1 ∈ CubeDisk.openBox n → s.1.1 x = b) :
    Ω^ (Fin n) B b :=
  have he : ∀ t : Fin n → I, (closedBallHomeomorphProd n).symm (0, t) ∈
      CubeDisk.boundary (n + 1) := fun t ↦ (CubeDisk.mem_boundary_iff_prodBoundary _).2
    (mem_of_eq_of_mem ((closedBallHomeomorphProd n).apply_symm_apply _)
      (Cube.mk_zero_mem_prodBoundary t))
  ⟨⟨fun t ↦ s.1.1 ⟨(closedBallHomeomorphProd n).symm (0, t), he t⟩, by fun_prop⟩, fun t ht ↦
    hs _ (.inr (mem_of_eq_of_mem
      (congrArg Prod.snd ((closedBallHomeomorphProd n).apply_symm_apply _)) ht))⟩

/-- Every element of `π_{n+1}(h, b)` is represented by a square `(a, c)` for which `a` is constant
on all faces of the cube except `0 × Iⁿ`. -/
theorem exists_square_openBox (c : SquareHomotopySet h b (n + 1)) :
    ∃ s : PointedSquare h b (n + 1), Quotient.mk _ s = c ∧
      ∀ x : CubeDisk.boundary (n + 1), x.1 ∈ CubeDisk.openBox n → s.1.1 x = b := by
  obtain ⟨d, rfl⟩ := (mapSquareEquiv h b n).surjective c
  obtain ⟨p, rfl⟩ := RelHomotopyGroup.mk_surjective d
  refine ⟨_, (mapSquareEquiv_mk p).symm, fun x hx ↦ ?_⟩
  refine (MappingCylinder.isClosedEmbedding_incl (f := h)).injective ?_
  exact (incl_squareOfCylinderMap _ _ x).trans
    ((isCylinderBoxMap_cylinderMapOfLoop p).openBox x.1 hx)

/-- **The map `π_{n+1}(h, b) → π_n(B, b)` sends the class of a square `(a, c)` for which `a` is
constant on all faces of the cube except `0 × Iⁿ` to the class of the restriction of `a` to
`0 × Iⁿ`.** -/
theorem squareToSource_mk (s : PointedSquare h b (n + 1))
    (hs : ∀ x : CubeDisk.boundary (n + 1), x.1 ∈ CubeDisk.openBox n → s.1.1 x = b) :
    squareToSource h b n (Quotient.mk _ s) = ⟦faceOfSquare s hs⟧ := by
  obtain ⟨g, hg, hgs, hj⟩ := exists_cylinderMap_of_square s
  have hg' : IsCylinderBoxMap b g := ⟨hg.boundary, fun x hx ↦
    (hgs ⟨x, CubeDisk.openBox_subset_boundary n hx⟩).trans (congrArg _ (hs _ hx))⟩
  have h1 : (mapSquareEquiv h b n).symm (Quotient.mk _ s) =
      RelHomotopyGroup.mk (loopOfCylinderMap g hg') := by
    refine (Equiv.symm_apply_eq _).2 (Eq.trans ?_ (mapSquareEquiv_mk _).symm)
    refine (Quotient.sound hj).trans (congrArg (Quotient.mk _) (Subtype.ext ?_))
    refine Prod.ext (ContinuousMap.ext fun x ↦ ?_) (ContinuousMap.ext fun x ↦ ?_)
    · refine (MappingCylinder.isClosedEmbedding_incl (f := h)).injective ?_
      rw [incl_squareOfCylinderMap, incl_squareOfCylinderMap, cylinderMapOfLoop_loopOfCylinderMap]
    · rw [squareOfCylinderMap_snd, squareOfCylinderMap_snd, cylinderMapOfLoop_loopOfCylinderMap]
  unfold squareToSource
  rw [h1]
  refine (MapHomotopyGroup.bijective_sourceMap (h := h) (b := b)).injective ?_
  refine (MapHomotopyGroup.sourceMap_toSource _).trans ?_
  refine (RelHomotopyGroup.boundary_mk _).trans (congrArg _ (GenLoop.ext _ _ fun t ↦ ?_))
  have he : (closedBallHomeomorphProd n).symm (0, t) ∈ CubeDisk.boundary (n + 1) :=
    (CubeDisk.mem_boundary_iff_prodBoundary _).2 (mem_of_eq_of_mem
      ((closedBallHomeomorphProd n).apply_symm_apply _) (Cube.mk_zero_mem_prodBoundary t))
  refine (RelGenLoop.boundary_apply_eq_iff _ _ _).2 (Eq.trans (hgs ⟨_, he⟩) ?_)
  refine congrArg (Subtype.val : range (MappingCylinder.incl h) → MappingCylinder h)
    (?_ : (⟨_, mem_range_self _⟩ : range (MappingCylinder.incl h)) = _)
  exact ((GenLoop.map_apply (MapHomotopyGroup.sourceCopy h) (MapHomotopyGroup.sourceCopy_apply b)
    (faceOfSquare s hs) t).trans (MapHomotopyGroup.sourceCopy_apply _)).symm

/-! ### Exactness -/

/-- **Exactness at `π_{n+1}(Y, h b)`.** -/
theorem mem_range_map_iff_squareOfTarget (c : HomotopyGroup (Fin (n + 1)) Y (h b)) :
    c ∈ range (HomotopyGroup.map (x := b) h rfl) ↔ squareOfTarget h b n c = default := by
  have h1 := MapHomotopyGroup.mem_range_map_iff (h := h) (b := b)
    (a := HomotopyGroup.congrEquiv (finSuccEquiv n) c)
  rw [← (mapSquareEquiv h b n).injective.eq_iff, mapSquareEquiv_default] at h1
  refine Iff.trans ⟨?_, ?_⟩ h1
  · rintro ⟨a, rfl⟩
    exact ⟨HomotopyGroup.congrEquiv (finSuccEquiv n) a, HomotopyGroup.map_congrEquiv _ _ _ _⟩
  · rintro ⟨a, ha⟩
    refine ⟨(HomotopyGroup.congrEquiv (finSuccEquiv n)).symm a,
      (HomotopyGroup.congrEquiv (finSuccEquiv n)).injective ?_⟩
    rw [← HomotopyGroup.map_congrEquiv, Equiv.apply_symm_apply]
    exact ha

/-- **Exactness at `π_{n+1}(h, b)`.** -/
theorem mem_range_squareOfTarget_iff (c : SquareHomotopySet h b (n + 1)) :
    c ∈ range (squareOfTarget h b n) ↔ squareToSource h b n c = ⟦GenLoop.const⟧ := by
  refine Iff.trans ⟨?_, ?_⟩ (MapHomotopyGroup.mem_range_ofTarget_iff (h := h) (b := b)
    (a := (mapSquareEquiv h b n).symm c))
  · rintro ⟨a, rfl⟩
    exact ⟨_, ((mapSquareEquiv h b n).symm_apply_apply _).symm⟩
  · rintro ⟨a, ha⟩
    refine ⟨(HomotopyGroup.congrEquiv (finSuccEquiv n)).symm a, ?_⟩
    unfold squareOfTarget
    rw [Equiv.apply_symm_apply, ha, Equiv.apply_symm_apply]

/-- **Exactness at `π_n(B, b)`.** -/
theorem mem_range_squareToSource_iff (a : HomotopyGroup (Fin n) B b) :
    a ∈ range (squareToSource h b n) ↔
      HomotopyGroup.map h rfl a = (⟦GenLoop.const⟧ : HomotopyGroup (Fin n) Y (h b)) := by
  refine Iff.trans ⟨?_, ?_⟩ (MapHomotopyGroup.mem_range_toSource_iff (h := h) (b := b) (a := a))
  · rintro ⟨c, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨c, rfl⟩
    exact ⟨mapSquareEquiv h b n c, congrArg _ ((mapSquareEquiv h b n).symm_apply_apply c)⟩

/-! ### Homomorphisms -/

variable (h b n) in
/-- `π_q(Y, h b) → π_q(h, b)` as a homomorphism, `q ≥ 2`. -/
def squareOfTargetHom :
    HomotopyGroup (Fin (n + 2)) Y (h b) →* SquareHomotopySet h b (n + 2) :=
  ((SquareHomotopySet.mulEquiv h b n).toMonoidHom.comp MapHomotopyGroup.ofTargetHom).comp
    (HomotopyGroup.congrMulEquiv (finSuccEquiv (n + 1))).toMonoidHom

@[simp]
theorem squareOfTargetHom_apply (c : HomotopyGroup (Fin (n + 2)) Y (h b)) :
    squareOfTargetHom h b n c = squareOfTarget h b (n + 1) c :=
  congrArg (fun d ↦ mapSquareEquiv h b (n + 1) (MapHomotopyGroup.ofTarget d))
    (HomotopyGroup.congrMulEquiv_apply _ c)

variable (h b n) in
/-- `π_q(h, b) → π_{q-1}(B, b)` as a homomorphism, `q ≥ 2`. -/
def squareToSourceHom : SquareHomotopySet h b (n + 2) →* HomotopyGroup (Fin (n + 1)) B b :=
  MapHomotopyGroup.toSourceHom.comp (SquareHomotopySet.mulEquiv h b n).symm.toMonoidHom

@[simp]
theorem squareToSourceHom_apply (c : SquareHomotopySet h b (n + 2)) :
    squareToSourceHom h b n c = squareToSource h b (n + 1) c := rfl

end TopComb
