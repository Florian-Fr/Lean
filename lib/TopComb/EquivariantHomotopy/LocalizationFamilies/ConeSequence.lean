module

public import TopComb.EquivariantHomotopy.LocalizationFamilies.WedgeAxiom

/-!
# The long exact sequence of a mapping cone in a stable homology theory

Let `f : X → Y` be a pointed `G`-map with mapping cone `C(f)`, and let `q : C(f) → S¹ ∧ X` be the
map which collapses `Y`. For a stable equivariant homology theory `h` the sequence
`h_a(X) → h_a(Y) → h_a(C(f)) → h_a(S¹ ∧ X) → h_a(S¹ ∧ Y)` is exact. The exactness at `h_a(Y)` is an
axiom. The two other parts (`StableHomologyTheory.exact_coneIncl_collapse` and
`StableHomologyTheory.exact_collapse_suspension`) follow, since up to homotopy the inclusion of
`C(f)` in the cone of `Y → C(f)` factors through `q`, and the inclusion of `S¹ ∧ X` in the cone of
`q` factors through `S¹ ∧ f`.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory unitInterval TauCeti

universe u v w

namespace TopComb

namespace PointedGSpace

variable {G : Type v} [Group G] {X Y B : PointedGSpace.{u} G} (f : X ⟶ Y)

/-- The point `[x, t]` of the mapping cone `C(f)`. -/
def conePoint (x : X) (t : I) : cone f := MappingCone.cone X.smul_pt (map f) x t

theorem continuous_conePoint : Continuous fun p : X × I ↦ conePoint f p.1 p.2 :=
  MappingCone.continuous_cone _ _

theorem conePoint_one (x : X) : conePoint f x 1 = (map (coneIncl f)).1 ((map f).1 x) :=
  MappingCone.cone_one _ _ x

theorem conePoint_zero (x : X) : conePoint f x 0 = (cone f).pt := MappingCone.cone_zero _ _ x

theorem conePoint_pt (t : I) : conePoint f X.pt t = (cone f).pt := MappingCone.cone_pt _ _ t

theorem smul_conePoint (g : G) (x : X) (t : I) :
    g • conePoint f x t = conePoint f (g • x) t := rfl

/-- Two morphisms on a mapping cone are equal if they agree on the points `[x, t]` and on `Y`. -/
theorem cone_hom_ext {f₀ f₁ : cone f ⟶ B}
    (h : ∀ x t, (map f₀).1 (conePoint f x t) = (map f₁).1 (conePoint f x t))
    (h' : ∀ y, (map f₀).1 ((map (coneIncl f)).1 y) = (map f₁).1 ((map (coneIncl f)).1 y)) :
    f₀ = f₁ :=
  hom_ext_apply fun z ↦ MappingCone.induction (hx₀ := X.smul_pt) (f := map f)
    (p := fun z ↦ (map f₀).1 z = (map f₁).1 z) h h' z

/-- Two morphisms on a mapping cone are homotopic if there are compatible homotopies on
`X × [0, 1]` and on `Y`. -/
theorem cone_homotopic_of {f₀ f₁ : cone f ⟶ B} (P : I → X → I → B) (Q : I → Y → B)
    (hP : Continuous fun p : I × (X × I) ↦ P p.1 p.2.1 p.2.2)
    (hQ : Continuous fun p : I × Y ↦ Q p.1 p.2)
    (hPG : ∀ (g : G) s x t, P s (g • x) t = g • P s x t)
    (hQG : ∀ (g : G) s y, Q s (g • y) = g • Q s y)
    (hb : ∀ s, Q s Y.pt = B.pt) (h0 : ∀ s x, P s x 0 = B.pt) (hx : ∀ s t, P s X.pt t = B.pt)
    (h1 : ∀ s x, P s x 1 = Q s ((map f).1 x))
    (hP0 : ∀ x t, P 0 x t = (map f₀).1 (conePoint f x t))
    (hP1 : ∀ x t, P 1 x t = (map f₁).1 (conePoint f x t))
    (hQ0 : ∀ y, Q 0 y = (map f₀).1 ((map (coneIncl f)).1 y))
    (hQ1 : ∀ y, Q 1 y = (map f₁).1 ((map (coneIncl f)).1 y)) : Homotopic f₀ f₁ := by
  let H : I × cone f → B := fun p ↦ MappingCone.lift X.smul_pt (map f) (P p.1) (Q p.1)
    (fun x ↦ (h0 p.1 x).trans (hb p.1).symm) (fun t ↦ (hx p.1 t).trans (hb p.1).symm) (h1 p.1) p.2
  have hH : Continuous H := (MappingCone.continuous_prod_iff X.smul_pt (map f)).2 ⟨hP, hQ⟩
  have e0 : ∀ z, H (0, z) = (map f₀).1 z := fun z ↦ by
    induction z using MappingCone.induction with
    | hcone x t => exact hP0 x t
    | hincl y => exact hQ0 y
  have e1 : ∀ z, H (1, z) = (map f₁).1 z := fun z ↦ by
    induction z using MappingCone.induction with
    | hcone x t => exact hP1 x t
    | hincl y => exact hQ1 y
  have hHG : ∀ s (g : G) z, H (s, g • z) = g • H (s, z) := by
    intro s g z
    exact MappingCone.lift_smul X.smul_pt (map f) (p := P s) (q := Q s)
      (fun x ↦ (h0 s x).trans (hb s).symm) (fun t ↦ (hx s t).trans (hb s).symm) (h1 s)
      (fun g x t ↦ hPG g s x t) (fun g y ↦ hQG g s y) g z
  exact homotopic_mk H hH e0 e1 hHG hb

/-- The map `C(f) → C(f')`, `[x, t] ↦ [α(x), t]`, `y ↦ β(y)`, of a commutative square
`f' α = β f`. -/
def coneMap {X' Y' : PointedGSpace.{u} G} (f' : X' ⟶ Y') (α : X ⟶ X') (β : Y ⟶ Y')
    (h : α ≫ f' = f ≫ β) : cone f ⟶ cone f' :=
  MappingCone.desc X.smul_pt (map f) (fun x t ↦ conePoint f' ((map α).1 x) t)
    (fun y ↦ (map (coneIncl f')).1 ((map β).1 y))
    (fun _ ↦ (conePoint_zero f' _).trans (map (β ≫ coneIncl f')).2.symm)
    (fun t ↦ (congrArg (conePoint f' · t) (map α).2).trans
      ((conePoint_pt f' t).trans (map (β ≫ coneIncl f')).2.symm))
    (fun x ↦ (conePoint_one f' _).trans (congrArg (map (coneIncl f')).1
      (congrArg (fun k ↦ (map k).1 x) h)))
    ((continuous_conePoint f').comp (((map α).1.continuous.comp continuous_fst).prodMk
      continuous_snd))
    (map (β ≫ coneIncl f')).1.continuous
    (fun g x t ↦ (congrArg (conePoint f' · t) ((map α).1.map_smul g x)).trans
      (smul_conePoint f' g _ t).symm)
    (fun g y ↦ (map (β ≫ coneIncl f')).1.map_smul g y) (map (β ≫ coneIncl f')).2

theorem coneMap_conePoint {X' Y' : PointedGSpace.{u} G} (f' : X' ⟶ Y') (α : X ⟶ X') (β : Y ⟶ Y')
    (h : α ≫ f' = f ≫ β) (x : X) (t : I) :
    (map (coneMap f f' α β h)).1 (conePoint f x t) = conePoint f' ((map α).1 x) t := rfl

theorem coneIncl_comp_coneMap {X' Y' : PointedGSpace.{u} G} (f' : X' ⟶ Y') (α : X ⟶ X')
    (β : Y ⟶ Y') (h : α ≫ f' = f ≫ β) : coneIncl f ≫ coneMap f f' α β h = β ≫ coneIncl f' :=
  hom_ext_apply fun _ ↦ rfl

/-- **The map `q : C(f) → S¹ ∧ X`**, `[x, t] ↦ t ∧ x`, which collapses `Y`. -/
def coneToLine : cone f ⟶ (suspension (TrivialRep G 1)).obj X :=
  MappingCone.coneCollapse X.smul_pt (map f)

theorem coneToLine_conePoint (x : X) (t : I) :
    (map (coneToLine f)).1 (conePoint f x t) = Smash.mk (lineCoord G t) x := rfl

theorem coneIncl_comp_coneToLine : coneIncl f ≫ coneToLine f = constHom _ _ :=
  hom_ext_apply fun _ ↦ rfl

/-- The maps `q : C(f) → S¹ ∧ X` are natural. -/
theorem coneMap_comp_coneToLine {X' Y' : PointedGSpace.{u} G} (f' : X' ⟶ Y') (α : X ⟶ X')
    (β : Y ⟶ Y') (h : α ≫ f' = f ≫ β) : coneMap f f' α β h ≫ coneToLine f' =
      coneToLine f ≫ (suspension (TrivialRep G 1)).map α :=
  cone_hom_ext f (fun _ _ ↦ rfl) fun _ ↦ (map ((suspension (TrivialRep G 1)).map α)).2.symm

/-! ### The cone of `Y → C(f)` -/

theorem projIcc_unit_one : projIcc 0 1 zero_le_one (1 : ℝ) = (1 : I) := projIcc_right _

theorem projIcc_unit_zero : projIcc 0 1 zero_le_one (0 : ℝ) = (0 : I) := projIcc_left _

/-- The path in the cone of `Y → C(f)` which runs, for `0 ≤ r ≤ 1`, through the points `[x, r]` of
`C(f)` and, for `1 ≤ r ≤ 2`, through the points `[f(x), 2 - r]`. -/
def splicePath (r : ℝ) (x : X) : cone (coneIncl f) :=
  if r ≤ 1 then (map (coneIncl (coneIncl f))).1 (conePoint f x (projIcc 0 1 zero_le_one r))
  else conePoint (coneIncl f) ((map f).1 x) (projIcc 0 1 zero_le_one (2 - r))

theorem continuous_splicePath : Continuous fun p : ℝ × X ↦ splicePath f p.1 p.2 := by
  have h1 : Continuous fun p : ℝ × X ↦ (map (coneIncl (coneIncl f))).1
      (conePoint f p.2 (projIcc 0 1 zero_le_one p.1)) :=
    (map (coneIncl (coneIncl f))).1.continuous.comp ((continuous_conePoint f).comp
      (continuous_snd.prodMk ((continuous_projIcc (h := zero_le_one)).comp continuous_fst)))
  have h2 : Continuous fun p : ℝ × X ↦ conePoint (coneIncl f) ((map f).1 p.2)
      (projIcc 0 1 zero_le_one (2 - p.1)) :=
    (continuous_conePoint (coneIncl f)).comp (((map f).1.continuous.comp continuous_snd).prodMk
      ((continuous_projIcc (h := zero_le_one)).comp (continuous_const.sub continuous_fst)))
  refine continuous_if_le continuous_fst continuous_const h1.continuousOn h2.continuousOn
    fun p hp ↦ ?_
  · rw [hp, projIcc_unit_one, show (2 : ℝ) - 1 = 1 by norm_num, projIcc_unit_one, conePoint_one,
      conePoint_one]

theorem splicePath_of_le {r : ℝ} (hr : r ≤ 1) (x : X) : splicePath f r x =
    (map (coneIncl (coneIncl f))).1 (conePoint f x (projIcc 0 1 zero_le_one r)) := ite_eq_left hr

theorem splicePath_of_ge {r : ℝ} (hr : 1 ≤ r) (x : X) : splicePath f r x =
    conePoint (coneIncl f) ((map f).1 x) (projIcc 0 1 zero_le_one (2 - r)) := by
  rcases hr.eq_or_lt with rfl | h
  · rw [splicePath_of_le f le_rfl, projIcc_unit_one, show (2 : ℝ) - 1 = 1 by norm_num,
      projIcc_unit_one, conePoint_one, conePoint_one]
  · exact ite_eq_right (not_le.2 h)

theorem smul_splicePath (g : G) (r : ℝ) (x : X) :
    splicePath f r (g • x) = g • splicePath f r x := by
  rcases le_total r 1 with h | h
  · rw [splicePath_of_le f h, splicePath_of_le f h, ← smul_conePoint,
      (map (coneIncl (coneIncl f))).1.map_smul]
  · rw [splicePath_of_ge f h, splicePath_of_ge f h, (map f).1.map_smul, smul_conePoint]

theorem splicePath_pt (r : ℝ) : splicePath f r X.pt = (cone (coneIncl f)).pt := by
  rcases le_total r 1 with h | h
  · rw [splicePath_of_le f h, conePoint_pt]
    exact (map (coneIncl (coneIncl f))).2
  · rw [splicePath_of_ge f h, (map f).2, conePoint_pt]

theorem splicePath_zero (x : X) : splicePath f 0 x = (cone (coneIncl f)).pt := by
  rw [splicePath_of_le f zero_le_one, projIcc_unit_zero]
  exact (congrArg _ (conePoint_zero f x)).trans (map (coneIncl (coneIncl f))).2

theorem splicePath_two (x : X) : splicePath f 2 x = (cone (coneIncl f)).pt := by
  rw [splicePath_of_ge f one_le_two, sub_self, projIcc_unit_zero, conePoint_zero]

/-- The map `S¹ ∧ X → C(Y → C(f))` which runs through the cones over `X` and over `Y`. -/
def lineToCone : (suspension (TrivialRep G 1)).obj X ⟶ cone (coneIncl f) :=
  lineDesc X.smul_pt (cone (coneIncl f)).smul_pt (fun t x ↦ splicePath f (2 * (t : ℝ)) x)
    ((continuous_splicePath f).comp ((continuous_const.mul
      (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd))
    (fun g _ x ↦ smul_splicePath f g _ x)
    (fun x ↦ by rw [Icc.coe_zero, mul_zero, splicePath_zero])
    (fun x ↦ by rw [Icc.coe_one, mul_one, splicePath_two]) fun _ ↦ splicePath_pt f _

theorem lineToCone_mk (t : I) (x : X) : (map (lineToCone f)).1 (Smash.mk (lineCoord G t) x) =
    splicePath f (2 * (t : ℝ)) x := by
  unfold lineToCone
  exact lineDesc_mk _ _ _ _ _ _ _ _ t x

/-- Up to homotopy the inclusion `C(f) → C(Y → C(f))` factors through `C(f) → S¹ ∧ X`. -/
theorem coneToLine_comp_lineToCone :
    Homotopic (coneIncl (coneIncl f)) (coneToLine f ≫ lineToCone f) := by
  refine cone_homotopic_of f (fun s x t ↦ splicePath f ((t : ℝ) * (1 + s)) x)
    (fun s y ↦ conePoint (coneIncl f) y (σ s)) ?_ ?_ (fun g s x t ↦ smul_splicePath f g _ x)
    (fun g s y ↦ (smul_conePoint _ g y _).symm) (fun s ↦ conePoint_pt _ _) (fun s x ↦ ?_)
    (fun s t ↦ splicePath_pt f _) (fun s x ↦ ?_) (fun x t ↦ ?_) (fun x t ↦ ?_) (fun y ↦ ?_)
    fun y ↦ ?_
  · exact (continuous_splicePath f).comp (g := fun p : ℝ × X ↦ splicePath f p.1 p.2)
      (f := fun p : I × (X × I) ↦ ((p.2.2 : ℝ) * (1 + p.1), p.2.1)) (by fun_prop)
  · exact (continuous_conePoint _).comp (f := fun p : I × Y ↦ (p.2, σ p.1)) (by fun_prop)
  · rw [Icc.coe_zero, zero_mul, splicePath_zero]
  · rw [Icc.coe_one, one_mul, splicePath_of_ge f (by linarith [s.2.1])]
    refine congrArg _ (Subtype.ext ?_)
    rw [coe_projIcc, max_eq_right (le_min zero_le_one (by linarith [s.2.2])),
      min_eq_right (by linarith [s.2.1]), coe_symm_eq]
    ring
  · rw [Icc.coe_zero, add_zero, mul_one, splicePath_of_le f t.2.2, projIcc_val]
  · rw [map_comp_apply, coneToLine_conePoint, lineToCone_mk, Icc.coe_one]
    congr 1
    ring
  · rw [symm_zero, conePoint_one]
  · rw [symm_one, conePoint_zero, map_comp_apply]
    exact (map (lineToCone f)).2.symm

/-! ### The cone of `C(f) → S¹ ∧ X` -/

/-- The map `S¹ ∧ Y → C(q)`, `t ∧ y ↦ [y, t]`, for the map `q : C(f) → S¹ ∧ X`. -/
def lineToCollapseCone : (suspension (TrivialRep G 1)).obj Y ⟶ cone (coneToLine f) :=
  lineDesc Y.smul_pt (cone (coneToLine f)).smul_pt
    (fun t y ↦ conePoint (coneToLine f) ((map (coneIncl f)).1 y) t)
    ((continuous_conePoint _).comp (((map (coneIncl f)).1.continuous.comp
      continuous_snd).prodMk continuous_fst))
    (fun g t y ↦ by rw [(map (coneIncl f)).1.map_smul, smul_conePoint])
    (fun y ↦ conePoint_zero _ _)
    (fun y ↦ (conePoint_one _ _).trans (map (coneIncl (coneToLine f))).2)
    fun t ↦ (congrArg (conePoint _ · t) (map (coneIncl f)).2).trans (conePoint_pt _ t)

theorem lineToCollapseCone_mk (t : I) (y : Y) :
    (map (lineToCollapseCone f)).1 (Smash.mk (lineCoord G t) y) =
      conePoint (coneToLine f) ((map (coneIncl f)).1 y) t := by
  unfold lineToCollapseCone
  exact lineDesc_mk _ _ _ _ _ _ _ _ t y

/-- The function `t ↦ m + t (1 - m)` on the unit interval. -/
def riseFrom (m t : I) : I := σ (σ m * σ t)

theorem riseFrom_zero (m : I) : riseFrom m 0 = m := by
  rw [riseFrom, symm_zero, mul_one, symm_symm]

theorem riseFrom_one (m : I) : riseFrom m 1 = 1 := by
  rw [riseFrom, symm_one, mul_zero, symm_zero]

theorem riseFrom_one_left (t : I) : riseFrom 1 t = 1 := by
  rw [riseFrom, symm_one, zero_mul, symm_zero]

theorem riseFrom_zero_left (t : I) : riseFrom 0 t = t := by
  rw [riseFrom, symm_zero, one_mul, symm_symm]

/-- Up to homotopy the inclusion `S¹ ∧ X → C(q)` factors through `S¹ ∧ f`. -/
theorem suspension_comp_lineToCollapseCone : Homotopic (coneIncl (coneToLine f))
    ((suspension (TrivialRep G 1)).map f ≫ lineToCollapseCone f) := by
  -- the starting point of the path runs from `(0, 1)` through `(0, 0)` to `(1, 0)`
  let m : I → I := fun a ↦ projIcc 0 1 zero_le_one (2 * (a : ℝ) - 1)
  let n : I → I := fun a ↦ projIcc 0 1 zero_le_one (1 - 2 * (a : ℝ))
  have hm : Continuous m := continuous_projIcc.comp (by fun_prop)
  have hn : Continuous n := continuous_projIcc.comp (by fun_prop)
  have hmn : ∀ a, m a = 0 ∨ n a = 0 := fun a ↦ by
    rcases le_total (2 * (a : ℝ)) 1 with h | h
    · exact .inl (projIcc_of_le_left _ (by linarith))
    · exact .inr (projIcc_of_le_left _ (by linarith))
  have hr : Continuous fun p : I × I ↦ riseFrom p.1 p.2 := by
    unfold riseFrom
    fun_prop
  refine line_homotopic_of (cone (coneToLine f)).smul_pt
    (fun a t x ↦ conePoint (coneToLine f) (conePoint f x (riseFrom (m a) t)) (riseFrom (n a) t))
    ?_ (fun g a t x ↦ by rw [← smul_conePoint, ← smul_conePoint]) (fun a x ↦ ?_) (fun a x ↦ ?_)
    (fun a t ↦ ?_) (fun t x ↦ ?_) fun t x ↦ ?_
  · refine (continuous_conePoint _).comp (((continuous_conePoint f).comp
      (Continuous.prodMk (by fun_prop) (hr.comp (Continuous.prodMk (hm.comp continuous_fst)
        (by fun_prop))))).prodMk (hr.comp (Continuous.prodMk (hn.comp continuous_fst)
          (by fun_prop))))
  · rw [riseFrom_zero, riseFrom_zero]
    rcases hmn a with h | h
    · rw [h, conePoint_zero, conePoint_pt]
    · rw [h, conePoint_zero]
  · rw [riseFrom_one, riseFrom_one, conePoint_one, conePoint_one]
    exact (map (coneIncl (coneToLine f))).2
  · rw [conePoint_pt, conePoint_pt]
  · have h1 : m 0 = 0 := projIcc_of_le_left _ (by simp)
    have h2 : n 0 = 1 := projIcc_of_right_le _ (by simp)
    rw [h1, h2, riseFrom_one_left, riseFrom_zero_left, conePoint_one, coneToLine_conePoint]
    rfl
  · have h1 : m 1 = 1 := projIcc_of_right_le _ (by norm_num)
    have h2 : n 1 = 0 := projIcc_of_le_left _ (by norm_num)
    rw [h1, h2, riseFrom_one_left, riseFrom_zero_left, conePoint_one]
    exact (lineToCollapseCone_mk f t _).symm

end PointedGSpace

open PointedGSpace

/-! ### Exact sequences -/

namespace StableHomologyTheory

variable {G : Type u} [Group G] [Finite G] [TopologicalSpace G]
  {C : ObjectProperty (PointedGSpace.{u} G)} {A : Type*} [AddCommGroup A]
  (T : StableHomologyTheory.{u, u, w} C A) (hC : IsFamilyStable C) (a : A)

omit [TopologicalSpace G] in
variable {T} in
theorem map_apply_congr {X Y : C.FullSubcategory} {f g : X ⟶ Y} (h : Homotopic f.hom g.hom)
    (x : (T.h a).obj X) : (T.h a).map f x = (T.h a).map g x := by
  rw [T.homotopy_invariance a f g h]

variable {T} in
include hC in
/-- A constant morphism induces the zero homomorphism. -/
theorem map_apply_eq_zero {X Y : C.FullSubcategory} {f : X ⟶ Y}
    (h : Homotopic f.hom (constHom X.obj Y.obj)) (x : (T.h a).obj X) : (T.h a).map f x = 0 := by
  rw [T.map_eq_zero_of_homotopic_const hC.point a f h]
  rfl

variable {X Y : C.FullSubcategory} (f : X ⟶ Y)

/-- The map `Y → C(f)` as a morphism of `C`. -/
abbrev coneInclHom : Y ⟶ hC.coneObj f := ObjectProperty.homMk (coneIncl f.hom)

/-- The map `C(f) → S¹ ∧ X` as a morphism of `C`. -/
abbrev coneToLineHom : hC.coneObj f ⟶ hC.lineObj X := ObjectProperty.homMk (coneToLine f.hom)

/-- The map `S¹ ∧ f` as a morphism of `C`. -/
abbrev lineHom : hC.lineObj X ⟶ hC.lineObj Y :=
  ObjectProperty.homMk ((suspension (TrivialRep G 1)).map f.hom)

/-- **Exactness of `h_a(X) → h_a(Y) → h_a(C(f))`.** -/
theorem exact_map_coneIncl :
    Function.Exact ((T.h a).map f) ((T.h a).map (coneInclHom hC f)) :=
  T.exact a f (hC.cone f.hom X.property Y.property)

/-- **Exactness of `h_a(Y) → h_a(C(f)) → h_a(S¹ ∧ X)`.** -/
theorem exact_coneIncl_collapse :
    Function.Exact ((T.h a).map (coneInclHom hC f)) ((T.h a).map (coneToLineHom hC f)) := by
  intro z
  constructor
  · intro hz
    refine (T.exact_map_coneIncl hC a (coneInclHom hC f) z).1 ?_
    let l : hC.lineObj X ⟶ hC.coneObj (coneInclHom hC f) :=
      ObjectProperty.homMk (lineToCone f.hom)
    have h : (T.h a).map (coneInclHom hC (coneInclHom hC f)) z =
        (T.h a).map (coneToLineHom hC f ≫ l) z :=
      map_apply_congr a (coneToLine_comp_lineToCone f.hom) z
    rw [h, map_comp_apply, hz]
    exact map_zero ((T.h a).map l).hom
  · rintro ⟨y, rfl⟩
    rw [← map_comp_apply]
    exact map_apply_eq_zero hC a (.of_eq (coneIncl_comp_coneToLine f.hom)) y

/-- **Exactness of `h_a(C(f)) → h_a(S¹ ∧ X) → h_a(S¹ ∧ Y)`.** -/
theorem exact_collapse_suspension :
    Function.Exact ((T.h a).map (coneToLineHom hC f)) ((T.h a).map (lineHom hC f)) := by
  intro z
  constructor
  · intro hz
    refine (T.exact_map_coneIncl hC a (coneToLineHom hC f) z).1 ?_
    let l : hC.lineObj Y ⟶ hC.coneObj (coneToLineHom hC f) :=
      ObjectProperty.homMk (lineToCollapseCone f.hom)
    have h : (T.h a).map (coneInclHom hC (coneToLineHom hC f)) z =
        (T.h a).map (lineHom hC f ≫ l) z :=
      map_apply_congr a (suspension_comp_lineToCollapseCone f.hom) z
    rw [h, map_comp_apply, hz]
    exact map_zero ((T.h a).map l).hom
  · rintro ⟨y, rfl⟩
    rw [← map_comp_apply]
    refine map_apply_eq_zero hC a (Homotopic.trans (.of_eq ?_) (homotopic_mk
      (f₀ := MappingCone.coneShift X.obj.smul_pt Y.obj.smul_pt (map f.hom) 0)
      (fun p ↦ (MappingCone.coneShift X.obj.smul_pt Y.obj.smul_pt (map f.hom) p.1).1 p.2)
      (MappingCone.continuous_coneShift _ _ _) (fun _ ↦ rfl)
      (fun z ↦ congrArg (fun k ↦ k.1 z)
        (MappingCone.coneShift_one X.obj.smul_pt Y.obj.smul_pt (map f.hom)))
      (fun t g z ↦ (MappingCone.coneShift _ _ _ t).1.map_smul g z)
      fun t ↦ (MappingCone.coneShift _ _ _ t).2)) y
    exact (MappingCone.coneShift_zero X.obj.smul_pt Y.obj.smul_pt (map f.hom)).symm

end StableHomologyTheory

end TopComb
