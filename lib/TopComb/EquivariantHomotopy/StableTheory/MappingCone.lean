module

public import TopComb.EquivariantHomotopy.StableTheory.Pinch
public import TopComb.GCW.Adjunction

/-!
# The mapping cone of a pointed equivariant map

Let `f : X → Y` be a pointed `G`-map. The mapping cone `C(f)` (`TopComb.MappingCone f`) is obtained
from `X × [0, 1] + Y` by identifying `X × {0} ∪ {*} × [0, 1]` with a point and `(x, 1)` with `f(x)`
(T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, p. 142). It comes with the pointed `G`-map
`P(f) : Y → C(f)` (`TopComb.MappingCone.incl`) and the points `[x, t]`
(`TopComb.MappingCone.cone`).

* `TopComb.MappingCone.incl_comp_homotopic`: the composite `P(f) f` is null-homotopic.
* `TopComb.MappingCone.exists_extension`: for a locally compact pointed `G`-space `S`, a pointed
  `G`-map on `S ∧ Y` extends over `S ∧ C(f)` if its composite with `S ∧ f` is null-homotopic.
* `TopComb.MappingCone.smashCone`: the map `S ∧ C(f) → C(S ∧ f)`, `s ∧ [x, t] ↦ [s ∧ x, t]`.

The mapping cone is the adjunction space of `Y` and `X × [0, 1]` along the subspace
`X × {0, 1} ∪ {*} × [0, 1]`, whose points `(x, 0)` and `(*, t)` are glued to the base point of `Y`;
since `(*, 1)` is identified with `f(*) = *`, this is the space described above.
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval

namespace TopComb

variable {G : Type*} [Group G] {X Y : Type*} [TopologicalSpace X] [MulAction G X] {x₀ : X}
  [TopologicalSpace Y] [MulAction G Y] {y₀ : Y}

/-- The space `X × [0, 1]`, on which `G` acts through the first factor. -/
def ConeCylinder (X : Type*) : Type _ := X × I

namespace ConeCylinder

instance : TopologicalSpace (ConeCylinder X) := inferInstanceAs (TopologicalSpace (X × I))

instance : MulAction G (ConeCylinder X) where
  smul g p := (g • p.1, p.2)
  one_smul p := Prod.ext (one_smul G p.1) rfl
  mul_smul g h p := Prod.ext (mul_smul g h p.1) rfl

/-- The subspace `X × {0, 1} ∪ {*} × [0, 1]` of `X × [0, 1]`. -/
def ends (x₀ : X) : Set (ConeCylinder X) := {p | p.1 = x₀ ∨ p.2 = 0 ∨ p.2 = 1}

open Classical in
/-- The gluing map on `X × {0, 1} ∪ {*} × [0, 1]`: it is `f(x)` in `(x, 1)` and the base point in
the other points. -/
def glue (f : PointedEquivariantMap G X Y x₀ y₀) (p : ends x₀) : Y :=
  if p.1.2 = 1 then f.1 p.1.1 else y₀

theorem isEquivariantGluing (f : PointedEquivariantMap G X Y x₀ y₀)
    (hx₀ : ∀ g : G, g • x₀ = x₀) :
    AdjunctionSpace.IsEquivariantGluing G (ends x₀) (glue f) where
  smul_mem g p hp := hp.imp (fun h ↦ (congrArg (g • ·) h).trans (hx₀ g)) id
  map_smul g p := by
    have hy₀ : g • y₀ = y₀ := by rw [← f.2, ← f.1.map_smul, hx₀]
    by_cases h : p.1.2 = 1
    · refine (ite_eq_left h).trans ((f.1.map_smul g p.1.1).trans ?_)
      exact congrArg (g • ·) (ite_eq_left h).symm
    · exact (ite_eq_right h).trans (hy₀.symm.trans (congrArg (g • ·) (ite_eq_right h).symm))

end ConeCylinder

/-- **The mapping cone `C(f)`** of a pointed `G`-map `f : X → Y` (T. tom Dieck, *Transformation
Groups*, p. 142); the proof `hx₀` that the base point of `X` is fixed defines the action. -/
def MappingCone (_ : ∀ g : G, g • x₀ = x₀) (f : PointedEquivariantMap G X Y x₀ y₀) : Type _ :=
  AdjunctionSpace (ConeCylinder.ends x₀) (ConeCylinder.glue f)

namespace MappingCone

variable (hx₀ : ∀ g : G, g • x₀ = x₀) (f : PointedEquivariantMap G X Y x₀ y₀)

instance : TopologicalSpace (MappingCone hx₀ f) :=
  inferInstanceAs (TopologicalSpace (AdjunctionSpace _ (ConeCylinder.glue f)))

instance : MulAction G (MappingCone hx₀ f) :=
  AdjunctionSpace.mulAction (ConeCylinder.isEquivariantGluing f hx₀)

/-- The point `[x, t]` of `C(f)`. -/
def cone (x : X) (t : I) : MappingCone hx₀ f :=
  AdjunctionSpace.inl ((x, t) : X × I)

/-- The base point of `C(f)`. -/
def base : MappingCone hx₀ f := AdjunctionSpace.inr y₀

/-- **The pointed `G`-map `P(f) : Y → C(f)`** (T. tom Dieck, *Transformation Groups*, p. 142). -/
def incl : PointedEquivariantMap G Y (MappingCone hx₀ f) y₀ (base hx₀ f) :=
  ⟨⟨⟨fun y ↦ AdjunctionSpace.inr y, AdjunctionSpace.continuous_inr⟩, fun _ _ ↦ rfl⟩, rfl⟩

theorem cone_eq_of_mem {x : X} {t : I} (h : x = x₀ ∨ t = 0 ∨ t = 1) : cone hx₀ f x t =
    (incl hx₀ f).1 (ConeCylinder.glue f ⟨(x, t), h⟩) :=
  AdjunctionSpace.inl_eq_inr_of_mem (A := ConeCylinder.ends x₀) h

theorem cone_one (x : X) : cone hx₀ f x 1 = (incl hx₀ f).1 (f.1 x) :=
  (cone_eq_of_mem hx₀ f (.inr (.inr rfl))).trans
    (congrArg (fun y ↦ (incl hx₀ f).1 y) (ite_eq_left rfl))

theorem cone_zero (x : X) : cone hx₀ f x 0 = base hx₀ f :=
  (cone_eq_of_mem hx₀ f (.inr (.inl rfl))).trans
    (congrArg (fun y ↦ (incl hx₀ f).1 y) (ite_eq_right (zero_ne_one' I)))

theorem cone_pt (t : I) : cone hx₀ f x₀ t = base hx₀ f := by
  by_cases h : t = 1
  · rw [h, cone_one, f.2]
    rfl
  · exact (cone_eq_of_mem hx₀ f (.inl rfl)).trans
      (congrArg (fun y ↦ (incl hx₀ f).1 y) (ite_eq_right h))

theorem smul_cone (g : G) (x : X) (t : I) : g • cone hx₀ f x t = cone hx₀ f (g • x) t := rfl

theorem smul_base (g : G) : g • base hx₀ f = base hx₀ f := by
  rw [← cone_zero hx₀ f x₀, smul_cone, hx₀]

variable {hx₀ f} in
@[elab_as_elim]
theorem induction {p : MappingCone hx₀ f → Prop} (hcone : ∀ x t, p (cone hx₀ f x t))
    (hincl : ∀ y, p ((incl hx₀ f).1 y)) (z) : p z := by
  rcases AdjunctionSpace.inl_or_inr z with ⟨x, rfl⟩ | ⟨y, rfl⟩
  exacts [hcone x.1 x.2, hincl y]

theorem continuous_cone : Continuous fun p : X × I ↦ cone hx₀ f p.1 p.2 :=
  AdjunctionSpace.continuous_inl

/-- Continuity of functions on `W × C(f)` for a locally compact space `W`. -/
theorem continuous_prod_iff {W Z : Type*} [TopologicalSpace W] [LocallyCompactSpace W]
    [TopologicalSpace Z] {g : W × MappingCone hx₀ f → Z} :
    Continuous g ↔ (Continuous fun p : W × (X × I) ↦ g (p.1, cone hx₀ f p.2.1 p.2.2)) ∧
      Continuous fun p : W × Y ↦ g (p.1, (incl hx₀ f).1 p.2) :=
  AdjunctionSpace.continuous_prod_iff

section Lift

variable {C : Type*}

/-- The function on `C(f)` given by a function `p` on `X × [0, 1]` and a function `q` on `Y`. -/
def lift (p : X → I → C) (q : Y → C) (h0 : ∀ x, p x 0 = q y₀) (hx : ∀ t, p x₀ t = q y₀)
    (h1 : ∀ x, p x 1 = q (f.1 x)) : MappingCone hx₀ f → C :=
  Quot.lift (Sum.elim (fun z ↦ p z.1 z.2) q) (by
    rintro _ _ ⟨⟨⟨x, t⟩, h⟩⟩
    change p x t = q (ConeCylinder.glue f ⟨(x, t), h⟩)
    by_cases ht : t = 1
    · subst ht
      exact (h1 x).trans (congrArg q (ite_eq_left rfl).symm)
    · refine Eq.trans ?_ (congrArg q (ite_eq_right ht).symm)
      rcases h with h | h | h
      · obtain rfl : x = x₀ := h
        exact hx t
      · obtain rfl : t = 0 := h
        exact h0 x
      · exact absurd h ht)

variable {p : X → I → C} {q : Y → C} (h0 : ∀ x, p x 0 = q y₀) (hx : ∀ t, p x₀ t = q y₀)
  (h1 : ∀ x, p x 1 = q (f.1 x))

theorem lift_cone (x : X) (t : I) : lift hx₀ f p q h0 hx h1 (cone hx₀ f x t) = p x t := rfl

theorem lift_incl (y : Y) : lift hx₀ f p q h0 hx h1 ((incl hx₀ f).1 y) = q y := rfl

theorem continuous_lift [TopologicalSpace C] (hp : Continuous fun z : X × I ↦ p z.1 z.2)
    (hq : Continuous q) : Continuous (lift hx₀ f p q h0 hx h1) :=
  continuous_quot_lift _ (hp.sumElim hq)

theorem lift_smul [MulAction G C] (hp : ∀ (g : G) x t, p (g • x) t = g • p x t)
    (hq : ∀ (g : G) y, q (g • y) = g • q y) (g : G) (z : MappingCone hx₀ f) :
    lift hx₀ f p q h0 hx h1 (g • z) = g • lift hx₀ f p q h0 hx h1 z := by
  induction z using MappingCone.induction with
  | hcone x t => exact hp g x t
  | hincl y => exact hq g y

/-- The pointed `G`-map on `C(f)` given by a function `p` on `X × [0, 1]` and a function `q` on
`Y`. -/
def desc [TopologicalSpace C] [MulAction G C] {c₀ : C} (p : X → I → C) (q : Y → C)
    (h0 : ∀ x, p x 0 = q y₀) (hx : ∀ t, p x₀ t = q y₀) (h1 : ∀ x, p x 1 = q (f.1 x))
    (hp : Continuous fun z : X × I ↦ p z.1 z.2) (hq : Continuous q)
    (hpG : ∀ (g : G) x t, p (g • x) t = g • p x t) (hqG : ∀ (g : G) y, q (g • y) = g • q y)
    (hc : q y₀ = c₀) : PointedEquivariantMap G (MappingCone hx₀ f) C (base hx₀ f) c₀ :=
  ⟨⟨⟨lift hx₀ f p q h0 hx h1, continuous_lift hx₀ f h0 hx h1 hp hq⟩,
    lift_smul hx₀ f h0 hx h1 hpG hqG⟩, hc⟩

end Lift

/-- **The composite `P(f) f` is null-homotopic.** -/
theorem incl_comp_homotopic : PointedEquivariantHomotopic ((incl hx₀ f).comp f)
    (.const x₀ (smul_base hx₀ f)) := by
  refine PointedEquivariantHomotopic.symm ⟨{
    toFun := fun p ↦ cone hx₀ f p.2 p.1
    continuous_toFun := (continuous_cone hx₀ f).comp continuous_swap
    map_zero_left := cone_zero hx₀ f
    map_one_left := cone_one hx₀ f
    prop' := fun _ _ _ ↦ rfl }, cone_pt hx₀ f⟩

section Smash

variable {S : Type*} [TopologicalSpace S] [MulAction G S] {s₀ : S} {hs₀ : ∀ g : G, g • s₀ = s₀}
  [LocallyCompactSpace S] {hy₀ : ∀ g : G, g • y₀ = y₀} {B : Type*} [TopologicalSpace B]
  [MulAction G B] {b₀ : B}

variable (hs₀ hy₀) in
/-- The pointed `G`-map on `S ∧ C(f)` given by a pointed `G`-map `h` on `S ∧ Y` and a function `K`
on `S × X × [0, 1]`. -/
def smashDesc (hb₀ : ∀ g : G, g • b₀ = b₀)
    (h : PointedEquivariantMap G (Smash hs₀ hy₀) B Smash.base b₀) (K : S → X → I → B)
    (hK : Continuous fun p : S × (X × I) ↦ K p.1 p.2.1 p.2.2)
    (hG : ∀ (g : G) s x t, K (g • s) (g • x) t = g • K s x t) (hs : ∀ x t, K s₀ x t = b₀)
    (hx : ∀ s t, K s x₀ t = b₀) (h0 : ∀ s x, K s x 0 = b₀)
    (h1 : ∀ s x, K s x 1 = h.1 (Smash.mk s (f.1 x))) :
    PointedEquivariantMap G (Smash hs₀ (smul_base hx₀ f)) B Smash.base b₀ :=
  Smash.desc hs₀ (smul_base hx₀ f) hb₀ (fun s ↦ lift hx₀ f (K s) (fun y ↦ h.1 (Smash.mk s y))
      (fun x ↦ (h0 s x).trans (Smash.map_mk_right h s).symm)
      (fun t ↦ (hx s t).trans (Smash.map_mk_right h s).symm) (h1 s))
    ((continuous_prod_iff hx₀ f).2 ⟨hK, Smash.continuous_map_mk h⟩)
    (fun g s z ↦ by
      induction z using MappingCone.induction with
      | hcone x t => exact hG g s x t
      | hincl y => exact h.1.map_smul g (Smash.mk s y))
    (fun z ↦ by
      induction z using MappingCone.induction with
      | hcone x t => exact hs x t
      | hincl y => exact Smash.map_mk_left h y)
    fun s ↦ Smash.map_mk_right h s

/-- **Extension over the mapping cone**: if the composite of `h : S ∧ Y → B` with `S ∧ f` is
null-homotopic, then `h` is the restriction of a pointed `G`-map on `S ∧ C(f)`. -/
theorem exists_extension (hb₀ : ∀ g : G, g • b₀ = b₀)
    (h : PointedEquivariantMap G (Smash hs₀ hy₀) B Smash.base b₀)
    (hf : PointedEquivariantHomotopic (h.comp (smashMap hs₀ hx₀ hy₀ f)) (.const Smash.base hb₀)) :
    ∃ H : PointedEquivariantMap G (Smash hs₀ (smul_base hx₀ f)) B Smash.base b₀,
      H.comp (smashMap hs₀ hy₀ (smul_base hx₀ f) (incl hx₀ f)) = h := by
  obtain ⟨K, hK⟩ := hf.symm
  refine ⟨smashDesc hx₀ f hs₀ hy₀ hb₀ h (fun s x t ↦ K (t, Smash.mk s x))
    (K.continuous.comp ((continuous_snd.comp continuous_snd).prodMk (Collapse.continuous_mk.comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))))
    (fun g s x t ↦ K.map_smul t g (Smash.mk s x))
    (fun x t ↦ (congrArg (fun z ↦ K (t, z)) (Smash.mk_left x)).trans (hK t))
    (fun s t ↦ (congrArg (fun z ↦ K (t, z)) (Smash.mk_right s)).trans (hK t))
    (fun s x ↦ K.apply_zero _) (fun s x ↦ K.apply_one _), Smash.map_ext fun _ _ ↦ rfl⟩

variable (hs₀ hy₀) in
/-- The pointed `G`-map `S ∧ C(f) → C(S ∧ f)`, `s ∧ [x, t] ↦ [s ∧ x, t]`. -/
def smashCone : PointedEquivariantMap G (Smash hs₀ (smul_base hx₀ f))
    (MappingCone (x₀ := (Smash.base : Smash hs₀ hx₀)) Smash.smul_base (smashMap hs₀ hx₀ hy₀ f))
    Smash.base (base _ _) :=
  smashDesc hx₀ f hs₀ hy₀ (smul_base _ _) (incl _ _) (fun s x t ↦ cone _ _ (Smash.mk s x) t)
    ((continuous_cone _ _).comp ((Collapse.continuous_mk.comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
        (continuous_snd.comp continuous_snd)))
    (fun _ _ _ _ ↦ rfl) (fun x t ↦ (congrArg (cone _ _ · t) (Smash.mk_left x)).trans
        (cone_pt _ _ t))
    (fun s t ↦ (congrArg (cone _ _ · t) (Smash.mk_right s)).trans (cone_pt _ _ t))
    (fun _ _ ↦ cone_zero _ _ _) (fun _ _ ↦ cone_one _ _ _)

theorem smashCone_comp_smashMap_incl :
    (smashCone hx₀ f hs₀ hy₀).comp (smashMap hs₀ hy₀ (smul_base hx₀ f) (incl hx₀ f)) =
      incl _ (smashMap hs₀ hx₀ hy₀ f) :=
  Smash.map_ext fun _ _ ↦ rfl

end Smash

end MappingCone

end TopComb
