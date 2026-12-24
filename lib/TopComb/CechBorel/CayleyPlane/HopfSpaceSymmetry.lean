module

public import TopComb.CechBorel.CayleyPlane.HopfSpaceChart

/-!
# Symmetries of the mapping cone of the Hopf construction

Let `B : V × V → V` and `B' : W × W → W` be continuous maps, homogeneous in each variable, with
`|B(a, b)| = |a| |b|`. Linear isometries `f₁, f₂, f₃ : W → V` with `B(f₁ a, f₂ b) = f₃ B'(a, b)`
induce an embedding `[a : b : r] ↦ [f₁ a : f₂ b : r]` of the mapping cones of the Hopf
constructions. In particular three orthogonal representations `ρ₁, ρ₂, ρ₃` of a group `G` on `V`
with `B(ρ₁(g) a, ρ₂(g) b) = ρ₃(g) B(a, b)` induce an action of `G` on the mapping cone `X` of `B`.

* If `f₁, f₂, f₃` identify `W` with the fixed spaces of `ρ₁, ρ₂, ρ₃`, then the fixed point set of
  `G` on `X` is the mapping cone of `B'` (`IsometricAction.fixedPointsHomeomorph`).
* If `ρ₁` and `ρ₂` have no fixed vectors besides `0`, then the fixed point set is the disjoint union
  of a point and the unit sphere of `V^{ρ₃} ⊕ ℝ` (`IsometricAction.fixedPointsHomeomorphSum`).

## References

* G. E. Bredon, *Introduction to Compact Transformation Groups*, Section VII.4 (pp. 389–390).
-/

@[expose] public section

noncomputable section

open Set Topology Metric Module
open scoped OnePoint

namespace TopComb.KTheory

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- The orthogonal sum `W ⊕ W → V ⊕ V` of two linear isometries. -/
def doubleIsometry (f g : W →ₗᵢ[ℝ] V) : Double W →ₗᵢ[ℝ] Double V where
  toFun x := pair (f x.fst) (g x.snd)
  map_add' x y := congrArg (WithLp.toLp 2) (Prod.ext (f.map_add _ _) (g.map_add _ _))
  map_smul' r x := congrArg (WithLp.toLp 2) (Prod.ext (f.map_smul _ _) (g.map_smul _ _))
  norm_map' x := by
    change ‖pair (f x.fst) (g x.snd)‖ = ‖x‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_pair_sq, f.norm_map, g.norm_map,
      WithLp.prod_norm_sq_eq_of_L2]

/-- Linear isometries `f₁, f₂, f₃ : W → V` with `B(f₁ a, f₂ b) = f₃ B'(a, b)`. -/
structure BiradialMap.IsometricHom (B' : BiradialMap W) (B : BiradialMap V) where
  /-- The isometry for the first variable. -/
  left : W →ₗᵢ[ℝ] V
  /-- The isometry for the second variable. -/
  right : W →ₗᵢ[ℝ] V
  /-- The isometry for the values. -/
  target : W →ₗᵢ[ℝ] V
  map_toFun : ∀ a b, B.toFun (left a, right b) = target (B'.toFun (a, b))

namespace HopfSpace

variable {B : BiradialMap V} {B' : BiradialMap W} (φ : BiradialMap.IsometricHom B' B)

theorem homPoint_map (f : W →ₗᵢ[ℝ] V) (c : W) (r : ℝ) :
    OnePoint.map f (homPoint c r) = homPoint (f c) r := by
  by_cases hr : r = 0
  · rw [hr, homPoint_zero, homPoint_zero]
    rfl
  · rw [homPoint_of_ne _ hr, homPoint_of_ne _ hr, OnePoint.map_some, f.map_smul]

theorem isometryCone_homValue (a b : W) (r : ℝ) : isometryCone φ.target (B'.homValue a b r) =
    B.homValue (φ.left a) (φ.right b) r := by
  unfold BiradialMap.homValue BiradialMap.hopf
  rw [φ.map_toFun, φ.left.norm_map, φ.right.norm_map]
  refine congrArg (WithLp.toLp 2) (Prod.ext ?_ rfl)
  exact (φ.target.map_smul _ _).trans (congrArg _ (φ.target.map_smul _ _))

theorem norm_isometryCone' (f : W →ₗᵢ[ℝ] V) (w : WithLp 2 (W × ℝ)) : ‖isometryCone f w‖ = ‖w‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
    WithLp.prod_norm_sq_eq_of_L2]
  change ‖f w.fst‖ ^ 2 + _ = _
  rw [f.norm_map]
  rfl

/-- The map `[a : b : r] ↦ [f₁ a : f₂ b : r]`. -/
def mapFun (x : HopfSpace B') : HopfSpace B :=
  ⟨(OnePoint.map (doubleIsometry φ.left φ.right) x.1.1, isometryCone φ.target x.1.2), by
    obtain ⟨p, ⟨a, b, rfl⟩ | ⟨h, h'⟩⟩ := x
    · exact Or.inl ⟨φ.left a, φ.right b, Prod.ext (homPoint_map _ _ _)
        (isometryCone_homValue φ a b 1)⟩
    · refine Or.inr ⟨?_, (norm_isometryCone' _ _).trans h'⟩
      change OnePoint.map _ p.1 = ∞
      rw [h]
      rfl⟩

@[simp]
theorem mapFun_point (a b : W) (r : ℝ) (h h0 h') : mapFun φ (point B' a b r h h0) =
    point B (φ.left a) (φ.right b) r h' h0 :=
  ext (homPoint_map _ _ _) (isometryCone_homValue φ a b r)

theorem mapFun_cell (a b : W) : mapFun φ (cell B' a b) = cell B (φ.left a) (φ.right b) :=
  mapFun_point φ a b 1 _ _ _

theorem mapFun_injective : Function.Injective (mapFun φ) := fun x y h => by
  refine ext ?_ ?_
  · exact Option.map_injective (doubleIsometry φ.left φ.right).injective
      (congrArg (fun z : HopfSpace B => z.1.1) h)
  · have h2 : isometryCone φ.target x.1.2 = isometryCone φ.target y.1.2 :=
      congrArg (fun z : HopfSpace B => z.1.2) h
    have h3 := WithLp.toLp_injective 2 h2
    have h4 : x.1.2.fst = y.1.2.fst :=
      φ.target.injective (congrArg (fun q : V × ℝ => q.1) h3)
    have h5 : x.1.2.snd = y.1.2.snd := congrArg (fun q : V × ℝ => q.2) h3
    exact WithLp.ofLp_injective 2 (Prod.ext h4 h5)

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

/-- **The map of mapping cones** `[a : b : r] ↦ [f₁ a : f₂ b : r]` induced by linear isometries with
`B(f₁ a, f₂ b) = f₃ B'(a, b)`. -/
def map : C(HopfSpace B', HopfSpace B) where
  toFun := mapFun φ
  continuous_toFun := by
    have : ProperSpace (Double V) := FiniteDimensional.proper ℝ _
    have : ProperSpace (Double W) := FiniteDimensional.proper ℝ _
    have hp : IsEmbedding (poleFun (V := Double V)) :=
      (continuous_poleFun.isClosedEmbedding poleFun_injective).isEmbedding
    refine continuous_mk ?_ ?_
    · rw [hp.continuous_iff]
      have h : poleFun ∘ (fun x : HopfSpace B' => (mapFun φ x).1.1) =
          fun x => isometryCone (doubleIsometry φ.left φ.right) (poleFun x.1.1) :=
        funext fun x => poleFun_map _ _
      rw [h]
      have h1 := (continuous_poleFun (V := Double W)).comp (continuous_fst' (B := B'))
      have h2 := (doubleIsometry φ.left φ.right).continuous
      unfold isometryCone
      fun_prop
    · have h1 := continuous_snd' (B := B')
      have h2 := φ.target.continuous
      change Continuous fun x : HopfSpace B' => isometryCone φ.target x.1.2
      unfold isometryCone
      fun_prop

theorem isClosedEmbedding_map : IsClosedEmbedding (map φ) :=
  (map φ).continuous.isClosedEmbedding (mapFun_injective φ)

end HopfSpace

/-! ### Actions -/

/-- **Symmetries of a homogeneous map** `B : V × V → V`: three orthogonal representations of `G` on
`V` with `B(ρ₁(g) a, ρ₂(g) b) = ρ₃(g) B(a, b)`. -/
structure IsometricAction (G : Type*) [Group G] (B : BiradialMap V) where
  /-- The representation on the first variable. -/
  left : G →* (V ≃ₗᵢ[ℝ] V)
  /-- The representation on the second variable. -/
  right : G →* (V ≃ₗᵢ[ℝ] V)
  /-- The representation on the values. -/
  target : G →* (V ≃ₗᵢ[ℝ] V)
  map_toFun : ∀ g a b, B.toFun (left g a, right g b) = target g (B.toFun (a, b))

namespace IsometricAction

open HopfSpace

variable {G : Type*} [Group G] {B : BiradialMap V} (ρ : IsometricAction G B)

/-- The isometries given by an element of the group. -/
def hom (g : G) : BiradialMap.IsometricHom B B where
  left := (ρ.left g).toLinearIsometry
  right := (ρ.right g).toLinearIsometry
  target := (ρ.target g).toLinearIsometry
  map_toFun := ρ.map_toFun g

/-- Restriction of the symmetries to a group which maps to `G`. -/
def comp {H : Type*} [Group H] (f : H →* G) : IsometricAction H B where
  left := ρ.left.comp f
  right := ρ.right.comp f
  target := ρ.target.comp f
  map_toFun h := ρ.map_toFun (f h)

/-- **The action on the mapping cone**, `g [a : b : r] = [ρ₁(g) a : ρ₂(g) b : r]`. -/
@[instance_reducible]
def mulAction : MulAction G (HopfSpace B) where
  smul g x := mapFun (ρ.hom g) x
  one_smul x := by
    refine HopfSpace.ext ?_ (WithLp.ofLp_injective 2 (Prod.ext ?_ rfl))
    · change OnePoint.map (doubleIsometry (ρ.hom 1).left (ρ.hom 1).right) x.1.1 = x.1.1
      have h : ⇑(doubleIsometry (ρ.hom 1).left (ρ.hom 1).right) = id := funext fun z => by
        change pair (ρ.left 1 z.fst) (ρ.right 1 z.snd) = z
        rw [map_one, map_one]
        rfl
      rw [h, OnePoint.map_id]
      rfl
    · change ρ.target 1 x.1.2.fst = x.1.2.fst
      rw [map_one]
      rfl
  mul_smul g h x := by
    refine HopfSpace.ext ?_ (WithLp.ofLp_injective 2 (Prod.ext ?_ rfl))
    · change OnePoint.map (doubleIsometry (ρ.hom (g * h)).left (ρ.hom (g * h)).right) x.1.1 =
        OnePoint.map (doubleIsometry (ρ.hom g).left (ρ.hom g).right)
          (OnePoint.map (doubleIsometry (ρ.hom h).left (ρ.hom h).right) x.1.1)
      refine Eq.trans ?_ (congrFun (OnePoint.map_comp
        (doubleIsometry (ρ.hom g).left (ρ.hom g).right)
        (doubleIsometry (ρ.hom h).left (ρ.hom h).right)) x.1.1)
      refine congrFun (congrArg OnePoint.map (funext fun z => ?_)) x.1.1
      change pair (ρ.left (g * h) z.fst) (ρ.right (g * h) z.snd) =
        pair (ρ.left g (ρ.left h z.fst)) (ρ.right g (ρ.right h z.snd))
      rw [map_mul, map_mul]
      rfl
    · change ρ.target (g * h) x.1.2.fst = ρ.target g (ρ.target h x.1.2.fst)
      rw [map_mul]
      rfl

theorem smul_point (g : G) (a b : V) (r : ℝ) (h h0 h') :
    letI := ρ.mulAction
    g • point B a b r h h0 = point B (ρ.left g a) (ρ.right g b) r h' h0 :=
  mapFun_point (ρ.hom g) a b r h h0 h'

theorem smul_cell (g : G) (a b : V) :
    letI := ρ.mulAction
    g • cell B a b = cell B (ρ.left g a) (ρ.right g b) :=
  mapFun_cell (ρ.hom g) a b

theorem smul_coe_snd (g : G) (x : HopfSpace B) :
    letI := ρ.mulAction
    (g • x).1.2 = isometryCone (ρ.target g).toLinearIsometry x.1.2 := rfl

theorem smul_mem_base_iff (g : G) (x : HopfSpace B) :
    letI := ρ.mulAction
    g • x ∈ base B ↔ x ∈ base B := by
  change OnePoint.map _ x.1.1 = ∞ ↔ x.1.1 = ∞
  induction x.1.1 using OnePoint.rec with
  | infty => exact iff_of_true rfl rfl
  | coe c => exact iff_of_false (OnePoint.coe_ne_infty _) (OnePoint.coe_ne_infty _)

variable [FiniteDimensional ℝ V]

/-- The action on the mapping cone is continuous if the three representations are. -/
theorem continuousSMul [TopologicalSpace G]
    (h₁ : Continuous fun p : G × V => ρ.left p.1 p.2)
    (h₂ : Continuous fun p : G × V => ρ.right p.1 p.2)
    (h₃ : Continuous fun p : G × V => ρ.target p.1 p.2) :
    letI := ρ.mulAction
    ContinuousSMul G (HopfSpace B) := by
  let := ρ.mulAction
  have : ProperSpace (Double V) := FiniteDimensional.proper ℝ _
  have hp : IsEmbedding (poleFun (V := Double V)) :=
    (continuous_poleFun.isClosedEmbedding poleFun_injective).isEmbedding
  refine ⟨continuous_mk ?_ ?_⟩
  · rw [hp.continuous_iff]
    have h : poleFun ∘ (fun p : G × HopfSpace B => (p.1 • p.2).1.1) = fun p =>
        WithLp.toLp 2 (pair (ρ.left p.1 (poleFun p.2.1.1).fst.fst)
          (ρ.right p.1 (poleFun p.2.1.1).fst.snd), (poleFun p.2.1.1).snd) :=
      funext fun p => poleFun_map _ _
    rw [h]
    have h' := (continuous_poleFun (V := Double V)).comp
      ((continuous_fst' (B := B)).comp (continuous_snd (X := G)))
    have e₁ : Continuous fun p : G × HopfSpace B => ρ.left p.1 (poleFun p.2.1.1).fst.fst :=
      h₁.comp (continuous_fst.prodMk (by fun_prop))
    have e₂ : Continuous fun p : G × HopfSpace B => ρ.right p.1 (poleFun p.2.1.1).fst.snd :=
      h₂.comp (continuous_fst.prodMk (by fun_prop))
    fun_prop
  · have h' := (continuous_snd' (B := B)).comp (continuous_snd (X := G))
    have e₃ : Continuous fun p : G × HopfSpace B => ρ.target p.1 p.2.1.2.fst :=
      h₃.comp (continuous_fst.prodMk (by fun_prop))
    change Continuous fun p : G × HopfSpace B =>
      WithLp.toLp 2 (ρ.target p.1 p.2.1.2.fst, p.2.1.2.snd)
    fun_prop

theorem continuousConstSMul :
    letI := ρ.mulAction
    ContinuousConstSMul G (HopfSpace B) := by
  let := ρ.mulAction
  exact ⟨fun g => (HopfSpace.map (ρ.hom g)).continuous⟩

/-! ### Fixed points -/

variable [FiniteDimensional ℝ W] {B' : BiradialMap W}

omit [FiniteDimensional ℝ V] in
theorem isometryCone_eq_self_iff (f : V →ₗᵢ[ℝ] V) (w : WithLp 2 (V × ℝ)) :
    isometryCone f w = w ↔ f w.fst = w.fst :=
  ⟨fun h => congrArg WithLp.fst h, fun h => WithLp.ofLp_injective 2 (Prod.ext h rfl)⟩

omit [FiniteDimensional ℝ V] in
theorem cell_injective {a b a' b' : V} (h : cell B a b = cell B a' b') : a = a' ∧ b = b' := by
  have h1 : homPoint (pair a b) 1 = homPoint (pair a' b') 1 :=
    congrArg (fun x : HopfSpace B => x.1.1) h
  rw [homPoint_one, homPoint_one] at h1
  exact Prod.mk.inj (WithLp.toLp_injective 2 (OnePoint.coe_injective h1))

omit [FiniteDimensional ℝ V] in
theorem cell_mem_fixedPoints_iff (a b : V) :
    letI := ρ.mulAction
    cell B a b ∈ MulAction.fixedPoints G (HopfSpace B) ↔
      (∀ g, ρ.left g a = a) ∧ ∀ g, ρ.right g b = b := by
  let := ρ.mulAction
  constructor
  · intro h
    have h1 := fun g => cell_injective ((ρ.smul_cell g a b).symm.trans (h g))
    exact ⟨fun g => (h1 g).1, fun g => (h1 g).2⟩
  · rintro ⟨h1, h2⟩ g
    rw [ρ.smul_cell, h1, h2]

omit [FiniteDimensional ℝ V] in
theorem mem_fixedPoints_iff_of_mem_base {x : HopfSpace B} (hx : x ∈ base B) :
    letI := ρ.mulAction
    x ∈ MulAction.fixedPoints G (HopfSpace B) ↔ ∀ g, ρ.target g x.1.2.fst = x.1.2.fst := by
  let := ρ.mulAction
  refine forall_congr' fun g => ⟨fun h => ?_, fun h => HopfSpace.ext ?_ ?_⟩
  · exact (isometryCone_eq_self_iff (ρ.target g).toLinearIsometry x.1.2).1
      (congrArg (fun z : HopfSpace B => z.1.2) h)
  · exact ((ρ.smul_mem_base_iff g x).2 hx).trans (Eq.symm hx)
  · exact (isometryCone_eq_self_iff (ρ.target g).toLinearIsometry x.1.2).2 h

/-- **The fixed point set as a mapping cone**: if the isometries `f₁, f₂, f₃ : W → V` identify `W`
with the fixed spaces of `ρ₁, ρ₂, ρ₃`, and `B(f₁ a, f₂ b) = f₃ B'(a, b)`, then the fixed point set
is the image of the mapping cone of `B'`. -/
theorem range_map_eq_fixedPoints (φ : BiradialMap.IsometricHom B' B)
    (h₁ : ∀ a, (∀ g, ρ.left g a = a) ↔ a ∈ range φ.left)
    (h₂ : ∀ a, (∀ g, ρ.right g a = a) ↔ a ∈ range φ.right)
    (h₃ : ∀ a, (∀ g, ρ.target g a = a) ↔ a ∈ range φ.target) :
    letI := ρ.mulAction
    range (HopfSpace.map φ) = MulAction.fixedPoints G (HopfSpace B) := by
  let := ρ.mulAction
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    rcases eq_cell_or_eq_infty B' y with ⟨a, b, rfl⟩ | hy
    · change mapFun φ _ ∈ _
      rw [mapFun_cell, cell_mem_fixedPoints_iff]
      exact ⟨(h₁ _).2 ⟨a, rfl⟩, (h₂ _).2 ⟨b, rfl⟩⟩
    · have h : HopfSpace.map φ y ∈ base B := by
        change OnePoint.map _ y.1.1 = ∞
        rw [hy]
        rfl
      exact (ρ.mem_fixedPoints_iff_of_mem_base h).2 ((h₃ _).2 ⟨y.1.2.fst, rfl⟩)
  · intro hx
    rcases eq_cell_or_eq_infty B x with ⟨a, b, rfl⟩ | hx'
    · rw [cell_mem_fixedPoints_iff, h₁, h₂] at hx
      obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := hx
      exact ⟨cell B' a b, mapFun_cell φ a b⟩
    · obtain ⟨v, hv⟩ := (h₃ _).1 ((ρ.mem_fixedPoints_iff_of_mem_base hx').1 hx)
      have h : isometryCone φ.target (WithLp.toLp 2 (v, x.1.2.snd)) = x.1.2 :=
        WithLp.ofLp_injective 2 (Prod.ext hv rfl)
      have hn : ‖x.1.2‖ = 1 := by
        rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, WithLp.prod_norm_sq_eq_of_L2,
          Real.norm_eq_abs, sq_abs, norm_sq_of_mem_base hx', one_pow]
      refine ⟨⟨(∞, WithLp.toLp 2 (v, x.1.2.snd)), Or.inr ⟨rfl, ?_⟩⟩, HopfSpace.ext hx'.symm h⟩
      exact (norm_isometryCone' φ.target _).symm.trans ((congrArg norm h).trans hn)

/-- The fixed point set is homeomorphic to the mapping cone of `B'`. -/
def fixedPointsHomeomorph (φ : BiradialMap.IsometricHom B' B)
    (h₁ : ∀ a, (∀ g, ρ.left g a = a) ↔ a ∈ range φ.left)
    (h₂ : ∀ a, (∀ g, ρ.right g a = a) ↔ a ∈ range φ.right)
    (h₃ : ∀ a, (∀ g, ρ.target g a = a) ↔ a ∈ range φ.target) :
    letI := ρ.mulAction
    HopfSpace B' ≃ₜ MulAction.fixedPoints G (HopfSpace B) :=
  letI := ρ.mulAction
  (isClosedEmbedding_map φ).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (ρ.range_map_eq_fixedPoints φ h₁ h₂ h₃))

/-- **The fixed point set as a point and a sphere**: if `ρ₁` and `ρ₂` have no fixed vector besides
`0` and `f` identifies `W` with the fixed space of `ρ₃`, then the fixed point set consists of the
point `[0 : 0 : 1]` and the unit sphere of `W ⊕ ℝ`. -/
def fixedPointsHomeomorphSum (f : W →ₗᵢ[ℝ] V)
    (h₁ : ∀ a, (∀ g, ρ.left g a = a) → a = 0) (h₂ : ∀ a, (∀ g, ρ.right g a = a) → a = 0)
    (h₃ : ∀ a, (∀ g, ρ.target g a = a) ↔ a ∈ range f) :
    letI := ρ.mulAction
    PUnit.{1} ⊕ sphere (0 : WithLp 2 (W × ℝ)) 1 ≃ₜ MulAction.fixedPoints G (HopfSpace B) := by
  letI := ρ.mulAction
  let k : PUnit.{1} ⊕ sphere (0 : WithLp 2 (W × ℝ)) 1 → HopfSpace B := Sum.elim
    (fun _ => cell B 0 0) fun w => ⟨(∞, isometryCone f w.1), Or.inr ⟨rfl,
      (norm_isometryCone' f _).trans (mem_sphere_zero_iff_norm.1 w.2)⟩⟩
  have hk : Continuous k := by
    refine continuous_const.sumElim (continuous_mk continuous_const ?_)
    have := f.continuous
    change Continuous fun w : sphere (0 : WithLp 2 (W × ℝ)) 1 => isometryCone f w.1
    unfold isometryCone
    fun_prop
  have hne : ∀ x ∈ base B, cell B 0 0 ≠ x := by
    rintro x hx rfl
    change homPoint _ _ = ∞ at hx
    rw [homPoint_one] at hx
    exact OnePoint.coe_ne_infty _ hx
  have hinj : Function.Injective k := by
    rintro (x | x) (y | y) h
    · rfl
    · exact absurd h (hne _ rfl)
    · exact absurd h.symm (hne _ rfl)
    · have h2 := WithLp.toLp_injective 2 (congrArg (fun z : HopfSpace B => z.1.2) h)
      have h4 : x.1.fst = y.1.fst := f.injective (congrArg (fun q : V × ℝ => q.1) h2)
      have h5 : x.1.snd = y.1.snd := congrArg (fun q : V × ℝ => q.2) h2
      exact congrArg Sum.inr (Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext h4 h5)))
  have hr : range k = MulAction.fixedPoints G (HopfSpace B) := by
    ext x
    constructor
    · rintro ⟨y | y, rfl⟩
      · exact (ρ.cell_mem_fixedPoints_iff 0 0).2 ⟨fun g => map_zero _, fun g => map_zero _⟩
      · exact (ρ.mem_fixedPoints_iff_of_mem_base (by rfl)).2 ((h₃ _).2 ⟨y.1.fst, rfl⟩)
    · intro hx
      rcases eq_cell_or_eq_infty B x with ⟨a, b, rfl⟩ | hx'
      · obtain ⟨h, h'⟩ := (ρ.cell_mem_fixedPoints_iff a b).1 hx
        obtain rfl := h₁ a h
        obtain rfl := h₂ b h'
        exact ⟨Sum.inl PUnit.unit, rfl⟩
      · obtain ⟨v, hv⟩ := (h₃ _).1 ((ρ.mem_fixedPoints_iff_of_mem_base hx').1 hx)
        refine ⟨Sum.inr ⟨WithLp.toLp 2 (v, x.1.2.snd), ?_⟩, HopfSpace.ext hx'.symm
          (WithLp.ofLp_injective 2 (Prod.ext hv rfl))⟩
        rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
          WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, one_pow,
          ← norm_sq_of_mem_base hx', ← hv, f.norm_map]
        rfl
  exact (hk.isClosedEmbedding hinj).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr)

end IsometricAction

/-! ### Cyclic groups -/

section Cyclic

variable {H : Type*} [Group H] {p : ℕ}

/-- The homomorphism `ℤ_p → H` which takes the generator to an element `x` with `xᵖ = 1`. -/
def cyclicHom (x : H) (hx : x ^ p = 1) : Multiplicative (ZMod p) →* H :=
  (ZMod.lift p ⟨zmultiplesHom (Additive H) (Additive.ofMul x), by
    rw [zmultiplesHom_apply, natCast_zsmul, ← ofMul_pow, hx, ofMul_one]⟩).toMultiplicativeLeft

theorem cyclicHom_natCast (x : H) (hx : x ^ p = 1) (k : ℕ) :
    cyclicHom x hx (Multiplicative.ofAdd (k : ZMod p)) = x ^ k := by
  have h := ZMod.lift_coe p ⟨zmultiplesHom (Additive H) (Additive.ofMul x), by
    rw [zmultiplesHom_apply, natCast_zsmul, ← ofMul_pow, hx, ofMul_one]⟩ (k : ℤ)
  rw [Int.cast_natCast] at h
  exact (congrArg Additive.toMul h).trans (congrArg Additive.toMul (natCast_zsmul _ _))

theorem exists_eq_natCast [NeZero p] (g : Multiplicative (ZMod p)) :
    ∃ k : ℕ, g = Multiplicative.ofAdd (k : ZMod p) :=
  ⟨g.toAdd.val, (congrArg Multiplicative.ofAdd (ZMod.natCast_zmod_val g.toAdd)).symm⟩

theorem cyclicHom_fixed_iff [NeZero p] (L : V ≃ₗᵢ[ℝ] V) (hL : L ^ p = 1) (a : V) :
    (∀ g, cyclicHom L hL g a = a) ↔ L a = a := by
  constructor
  · intro h
    have h1 := h (Multiplicative.ofAdd ((1 : ℕ) : ZMod p))
    rwa [cyclicHom_natCast, pow_one] at h1
  · intro h g
    obtain ⟨k, rfl⟩ := exists_eq_natCast g
    rw [cyclicHom_natCast]
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ]
      change (L ^ k) (L a) = a
      rw [h, ih]

/-- **Symmetries of order `p`**: three isometries `L, R, M` of order `p` with
`B(L a, R b) = M B(a, b)` give an action of `ℤ_p`. -/
def IsometricAction.cyclic [NeZero p] {B : BiradialMap V} (L R M : V ≃ₗᵢ[ℝ] V) (hL : L ^ p = 1)
    (hR : R ^ p = 1) (hM : M ^ p = 1) (h : ∀ a b, B.toFun (L a, R b) = M (B.toFun (a, b))) :
    IsometricAction (Multiplicative (ZMod p)) B where
  left := cyclicHom L hL
  right := cyclicHom R hR
  target := cyclicHom M hM
  map_toFun g := by
    obtain ⟨k, rfl⟩ := exists_eq_natCast g
    rw [cyclicHom_natCast, cyclicHom_natCast, cyclicHom_natCast]
    induction k with
    | zero => exact fun a b => rfl
    | succ k ih =>
      intro a b
      rw [pow_succ, pow_succ, pow_succ]
      change B.toFun ((L ^ k) (L a), (R ^ k) (R b)) = (M ^ k) (M (B.toFun (a, b)))
      rw [ih, h]

end Cyclic

end TopComb.KTheory
