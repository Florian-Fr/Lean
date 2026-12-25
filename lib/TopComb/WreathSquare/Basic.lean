module

public import TopComb.Index.Antipodal
public import TopComb.Index.OrbitCover
public import TopComb.Cohomology.Projective.Detection
public import TopComb.TransformationGroups.OrbitSpace

@[expose] public section

/-!
# The space `(X × X × S^k)/±`

For a space `X` the group `ℤ/2 = {±1}` acts freely on `X × X × S^k`: the element `-1` exchanges
the two factors `X` and acts on the sphere by the antipodal map, `(x, y, s) ↦ (y, x, -s)`. The
orbit space `WreathSquare X k` is the bundle over `ℝP^k` with fibre `X × X` associated with the
antipodal cover `S^k → ℝP^k`. For `k = ∞` it would be the space `S^∞ ×_{ℤ/2} X²` of the Steenrod
construction.

* `WreathSquare.Cover X k`: the space `X × X × S^k` with this action; `WreathSquare.mk`: the
  projection to the orbit space, a principal double cover for every space `X`
  (`isQuotientCoveringMap_mk`) and an open quotient map (`isOpenQuotientMap_mk`).
* `mk_eq_mk_iff`, `exists_mk`, `lift`: the points of `WreathSquare X k` and the maps out of it.
* `WreathSquare X k` is compact, Hausdorff, nonempty, path-connected, second countable if `X` has
  the corresponding property.
* `mapOdd g ι`: the map induced by `g : X → Y` and an odd map `ι : S^k → S^l`; `map g` is the case
  `ι = id` and `mapSphere ι` the case `g = id`.
* `toProjective : WreathSquare X k → ℝP^k`: the bundle projection, and
  `fibre s : X × X → WreathSquare X k`, `(x, y) ↦ [x, y, s]`: the inclusion of the fibre over
  `[s]` (`range_fibre`). Any two of the maps `fibre s` are homotopic if `k ≥ 1`
  (`fibre_homotopic`).
* `homeomorphZero`: for `k = 0` the map `fibre s` is a homeomorphism of `X × X` onto
  `WreathSquare X 0`. `homeomorphProjective`: for a point `X` the space is `ℝP^k`.
-/

noncomputable section

namespace TopComb

open Topology Examples Set

/-- The space `X × X × S^k` with the action of `ℤ/2` for which `-1` exchanges the first two factors
and acts on the sphere by the antipodal map. -/
def WreathSquare.Cover (X : Type) (k : ℕ) : Type := X × X × Sphere k

namespace WreathSquare

variable {X Y Z : Type} {k l : ℕ}

namespace Cover

/-- The involution `(x, y, s) ↦ (y, x, -s)`. -/
def flip (p : Cover X k) : Cover X k := (p.2.1, p.1, -p.2.2)

theorem flip_involutive : Function.Involutive (flip (X := X) (k := k)) :=
  fun p ↦ Prod.ext rfl (Prod.ext rfl (neg_neg p.2.2))

instance : MulAction ℤˣ (Cover X k) := OrbitCover.signs flip flip_involutive

/-- The element `-1` acts by `(x, y, s) ↦ (y, x, -s)`. -/
theorem neg_one_smul (p : Cover X k) : (-1 : ℤˣ) • p = (p.2.1, p.1, -p.2.2) := rfl

variable [TopologicalSpace X] [TopologicalSpace Y]

instance : TopologicalSpace (Cover X k) := inferInstanceAs (TopologicalSpace (X × X × Sphere k))

instance [CompactSpace X] : CompactSpace (Cover X k) :=
  inferInstanceAs (CompactSpace (X × X × Sphere k))

instance [T2Space X] : T2Space (Cover X k) := inferInstanceAs (T2Space (X × X × Sphere k))

instance [Nonempty X] : Nonempty (Cover X k) :=
  have := sphere_nonempty k
  inferInstanceAs (Nonempty (X × X × Sphere k))

theorem continuous_flip : Continuous (flip (X := X) (k := k)) := by
  change Continuous fun p : X × X × Sphere k ↦ (p.2.1, p.1, -p.2.2)
  fun_prop

instance : ContinuousConstSMul ℤˣ (Cover X k) := ⟨fun g ↦ by
  rcases Int.units_eq_one_or g with rfl | rfl
  · exact continuous_id
  · exact continuous_flip (X := X)⟩

instance : ContinuousSMul ℤˣ (Cover X k) :=
  ⟨continuous_prod_of_discrete_left.mpr fun g ↦ continuous_const_smul g⟩

/-- The map of total spaces induced by a map `g : X → Y` and a map `ι` of spheres. -/
def map (g : C(X, Y)) (ι : C(Sphere k, Sphere l)) : C(Cover X k, Cover Y l) :=
  ⟨fun p : X × X × Sphere k ↦ ((g p.1, g p.2.1, ι p.2.2) : Y × Y × Sphere l), by fun_prop⟩

@[simp] theorem map_apply (g : C(X, Y)) (ι : C(Sphere k, Sphere l)) (x y : X) (s : Sphere k) :
    map g ι (x, y, s) = (g x, g y, ι s) := rfl

theorem map_neg_one_smul (g : C(X, Y)) {ι : C(Sphere k, Sphere l)} (hι : ∀ s, ι (-s) = -ι s)
    (p : Cover X k) : map g ι ((-1 : ℤˣ) • p) = (-1 : ℤˣ) • map g ι p :=
  congrArg (fun t ↦ ((g p.2.1, g p.1, t) : Y × Y × Sphere l)) (hι p.2.2)

/-- The projection `X × X × S^k → S^k`. -/
def toSphere : C(Cover X k, Sphere k) := ⟨fun p ↦ p.2.2, by
  change Continuous fun p : X × X × Sphere k ↦ p.2.2
  fun_prop⟩

@[simp] theorem toSphere_apply (x y : X) (s : Sphere k) : toSphere ((x, y, s) : Cover X k) = s :=
  rfl

/-- The projection `X × X × S^k → X × X`. -/
def toProd : C(Cover X k, X × X) := ⟨fun p ↦ (p.1, p.2.1), by
  change Continuous fun p : X × X × Sphere k ↦ (p.1, p.2.1)
  fun_prop⟩

@[simp] theorem toProd_apply (x y : X) (s : Sphere k) :
    toProd ((x, y, s) : Cover X k) = (x, y) := rfl

/-- The inclusion `X × X → X × X × S^k`, `(x, y) ↦ (x, y, s)`. -/
def slice (X : Type) [TopologicalSpace X] (s : Sphere k) : C(X × X, Cover X k) :=
  ⟨fun p ↦ ((p.1, p.2, s) : X × X × Sphere k), by fun_prop⟩

@[simp] theorem slice_apply (s : Sphere k) (p : X × X) : slice X s p = (p.1, p.2, s) := rfl

end Cover

end WreathSquare

/-- **The space `(X × X × S^k)/±`**, where `-1` exchanges the two factors `X` and acts on the sphere
by the antipodal map. It is the bundle over `ℝP^k` with fibre `X × X` associated with the antipodal
cover `S^k → ℝP^k`. -/
def WreathSquare (X : Type) (k : ℕ) : Type :=
  MulAction.orbitRel.Quotient ℤˣ (WreathSquare.Cover X k)

namespace WreathSquare

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] {k l m : ℕ}

instance : TopologicalSpace (WreathSquare X k) :=
  inferInstanceAs (TopologicalSpace (MulAction.orbitRel.Quotient ℤˣ (Cover X k)))

/-- The projection `(x, y, s) ↦ [x, y, s]` of the double cover. -/
def mk : C(Cover X k, WreathSquare X k) := ⟨Quotient.mk _, continuous_quotient_mk'⟩

theorem isOpenQuotientMap_mk : IsOpenQuotientMap (mk (X := X) (k := k)) :=
  MulAction.isOpenQuotientMap_quotientMk

theorem exists_mk (q : WreathSquare X k) : ∃ (x y : X) (s : Sphere k), mk (x, y, s) = q := by
  obtain ⟨p, rfl⟩ := isOpenQuotientMap_mk.surjective q
  exact ⟨p.1, p.2.1, p.2.2, rfl⟩

theorem mk_eq_mk_iff_smul {p q : Cover X k} : mk p = mk q ↔ p = q ∨ p = (-1 : ℤˣ) • q := by
  have h : mk p = mk q ↔ ∃ g : ℤˣ, g • q = p := Quotient.eq (r := MulAction.orbitRel ℤˣ (Cover X k))
  rw [h]
  constructor
  · rintro ⟨g, hg⟩
    rcases Int.units_eq_one_or g with rfl | rfl
    · exact Or.inl ((one_smul _ q).symm.trans hg).symm
    · exact Or.inr hg.symm
  · rintro (rfl | rfl)
    · exact ⟨1, one_smul _ _⟩
    · exact ⟨-1, rfl⟩

/-- `[x, y, s] = [x', y', s']` if and only if `(x, y, s)` is `(x', y', s')` or `(y', x', -s')`. -/
theorem mk_eq_mk_iff {x y x' y' : X} {s s' : Sphere k} :
    mk (x, y, s) = mk (x', y', s') ↔
      (x = x' ∧ y = y' ∧ s = s') ∨ (x = y' ∧ y = x' ∧ s = -s') := by
  have h (x' y' : X) (s' : Sphere k) :
      ((x, y, s) : X × X × Sphere k) = (x', y', s') ↔ x = x' ∧ y = y' ∧ s = s' :=
    Prod.mk_inj.trans (and_congr_right' Prod.mk_inj)
  exact mk_eq_mk_iff_smul.trans (or_congr (h x' y' s') (h y' x' (-s')))

@[simp] theorem mk_smul (p : Cover X k) : mk ((-1 : ℤˣ) • p) = mk p :=
  mk_eq_mk_iff_smul.mpr (Or.inr rfl)

/-- `[y, x, -s] = [x, y, s]`. -/
theorem mk_swap (x y : X) (s : Sphere k) : mk (y, x, -s) = mk (x, y, s) :=
  mk_eq_mk_iff.mpr (Or.inr ⟨rfl, rfl, rfl⟩)

/-- The projection `X × X × S^k → WreathSquare X k` is a principal double cover, for every
space `X`. -/
theorem isQuotientCoveringMap_mk : IsQuotientCoveringMap (mk (X := X) (k := k)) ℤˣ where
  toIsQuotientMap := isOpenQuotientMap_mk.isQuotientMap
  continuous_const_smul := continuous_const_smul
  apply_eq_iff_mem_orbit := Quotient.eq (r := MulAction.orbitRel ℤˣ (Cover X k))
  disjoint p := by
    obtain ⟨U, hU, h⟩ := (Geometry.antipodal_principal k).disjoint (Cover.toSphere p)
    refine ⟨Cover.toSphere ⁻¹' U, Cover.toSphere.continuous.continuousAt hU, fun g hg ↦ h g ?_⟩
    obtain ⟨_, ⟨q, hq, rfl⟩, hq'⟩ := hg
    refine ⟨Cover.toSphere (g • q), ⟨Cover.toSphere q, hq, ?_⟩, hq'⟩
    rcases Int.units_eq_one_or g with rfl | rfl
    · change (1 : ℤˣ) • Cover.toSphere q = Cover.toSphere ((1 : ℤˣ) • q)
      rw [one_smul, one_smul]
    · exact TauCeti.Sphere.neg_one_smul (Cover.toSphere q)

instance [CompactSpace X] : CompactSpace (WreathSquare X k) :=
  isOpenQuotientMap_mk.surjective.compactSpace mk.continuous

instance [T2Space X] : T2Space (WreathSquare X k) :=
  t2Space_orbitRel_quotient (G := ℤˣ) (X := Cover X k)

instance [Nonempty X] : Nonempty (WreathSquare X k) := Nonempty.map mk inferInstance

/-! ### Maps out of the space -/

section Lift

variable {A : Type*} [TopologicalSpace A]

omit [TopologicalSpace A] in
theorem factorsThrough_mk {f : X × X × Sphere k → A} (hf : ∀ x y s, f (y, x, -s) = f (x, y, s)) :
    Function.FactorsThrough (α := Cover X k) f mk := fun p q h ↦ by
  rcases mk_eq_mk_iff_smul.mp h with rfl | rfl
  · rfl
  · exact hf q.1 q.2.1 q.2.2

/-- A map `f` on `X × X × S^k` with `f (y, x, -s) = f (x, y, s)` descends to `WreathSquare X k`. -/
def lift (f : C(X × X × Sphere k, A)) (hf : ∀ x y s, f (y, x, -s) = f (x, y, s)) :
    C(WreathSquare X k, A) :=
  isOpenQuotientMap_mk.isQuotientMap.lift (X := Cover X k) f (factorsThrough_mk hf)

@[simp] theorem lift_mk (f : C(X × X × Sphere k, A)) (hf : ∀ x y s, f (y, x, -s) = f (x, y, s))
    (x y : X) (s : Sphere k) : lift f hf (mk (x, y, s)) = f (x, y, s) :=
  DFunLike.congr_fun (isOpenQuotientMap_mk.isQuotientMap.lift_comp (X := Cover X k) f
    (factorsThrough_mk hf)) (x, y, s)

/-- Two maps on `WreathSquare X k` that agree on the points `[x, y, s]` are equal. -/
theorem hom_ext {f g : C(WreathSquare X k, A)}
    (h : ∀ x y s, f (mk (x, y, s)) = g (mk (x, y, s))) : f = g :=
  ContinuousMap.ext fun q ↦ by
    obtain ⟨x, y, s, rfl⟩ := exists_mk q
    exact h x y s

/-- A function on `WreathSquare X k` is continuous if its composition with the projection is. -/
theorem continuous_iff {f : WreathSquare X k → A} :
    Continuous f ↔ Continuous fun p : X × X × Sphere k ↦ f (mk p) :=
  isOpenQuotientMap_mk.isQuotientMap.continuous_iff

end Lift

/-! ### Functoriality -/

/-- The map `[x, y, s] ↦ [g x, g y, ι s]` induced by a map `g : X → Y` and an odd map `ι` of
spheres. -/
def mapOdd (g : C(X, Y)) (ι : C(Sphere k, Sphere l)) (hι : ∀ s, ι (-s) = -ι s) :
    C(WreathSquare X k, WreathSquare Y l) :=
  lift (mk.comp (Cover.map g ι)) fun _ _ s ↦
    mk_eq_mk_iff.mpr (Or.inr ⟨rfl, rfl, hι s⟩)

@[simp] theorem mapOdd_mk (g : C(X, Y)) (ι : C(Sphere k, Sphere l)) (hι : ∀ s, ι (-s) = -ι s)
    (x y : X) (s : Sphere k) : mapOdd g ι hι (mk (x, y, s)) = mk (g x, g y, ι s) :=
  lift_mk _ _ x y s

theorem mapOdd_comp_mk (g : C(X, Y)) (ι : C(Sphere k, Sphere l)) (hι : ∀ s, ι (-s) = -ι s) :
    (mapOdd g ι hι).comp mk = mk.comp (Cover.map g ι) :=
  ContinuousMap.ext fun p ↦ mapOdd_mk g ι hι p.1 p.2.1 p.2.2

/-- The map `[x, y, s] ↦ [g x, g y, s]` induced by a map `g : X → Y`. -/
def map (g : C(X, Y)) : C(WreathSquare X k, WreathSquare Y k) :=
  mapOdd g (.id _) fun _ ↦ rfl

@[simp] theorem map_mk (g : C(X, Y)) (x y : X) (s : Sphere k) :
    map g (mk (x, y, s)) = mk (g x, g y, s) := mapOdd_mk g _ _ x y s

/-- The map `[x, y, s] ↦ [x, y, ι s]` induced by an odd map `ι` of spheres. -/
def mapSphere (X : Type) [TopologicalSpace X] (ι : C(Sphere k, Sphere l))
    (hι : ∀ s, ι (-s) = -ι s) : C(WreathSquare X k, WreathSquare X l) :=
  mapOdd (.id X) ι hι

@[simp] theorem mapSphere_mk (ι : C(Sphere k, Sphere l)) (hι : ∀ s, ι (-s) = -ι s) (x y : X)
    (s : Sphere k) : mapSphere X ι hι (mk (x, y, s)) = mk (x, y, ι s) := mapOdd_mk _ ι hι x y s

@[simp] theorem map_id : map (k := k) (.id X) = .id _ :=
  hom_ext fun x y s ↦ map_mk (.id X) x y s

theorem map_comp (g : C(Y, Z)) (f : C(X, Y)) :
    map (k := k) (g.comp f) = (map g).comp (map f) :=
  hom_ext fun x y s ↦ by simp

/-- A homeomorphism `X ≅ Y` induces a homeomorphism of the orbit spaces. -/
def congr (e : X ≃ₜ Y) : WreathSquare X k ≃ₜ WreathSquare Y k where
  toFun := map (e : C(X, Y))
  invFun := map (e.symm : C(Y, X))
  left_inv q := by
    obtain ⟨x, y, s, rfl⟩ := exists_mk q
    simp
  right_inv q := by
    obtain ⟨x, y, s, rfl⟩ := exists_mk q
    simp
  continuous_toFun := (map _).continuous
  continuous_invFun := (map _).continuous

/-! ### The projection to projective space and its fibres -/

/-- The bundle projection `[x, y, s] ↦ [s]`. -/
def toProjective (X : Type) [TopologicalSpace X] (k : ℕ) : C(WreathSquare X k, RP k) :=
  lift ((projection k).comp Cover.toSphere) fun _ _ s ↦ TauCeti.RealProjectiveSpace.mk_neg k s

@[simp] theorem toProjective_mk (x y : X) (s : Sphere k) :
    toProjective X k (mk (x, y, s)) = projection k s := lift_mk _ _ x y s

@[simp] theorem toProjective_map (g : C(X, Y)) (q : WreathSquare X k) :
    toProjective Y k (map g q) = toProjective X k q := by
  obtain ⟨x, y, s, rfl⟩ := exists_mk q
  simp

/-- The inclusion `(x, y) ↦ [x, y, s]` of the fibre over the point `[s]` of `ℝP^k`. -/
def fibre (X : Type) [TopologicalSpace X] (s : Sphere k) : C(X × X, WreathSquare X k) :=
  mk.comp (Cover.slice X s)

@[simp] theorem fibre_apply (s : Sphere k) (x y : X) : fibre X s (x, y) = mk (x, y, s) := rfl

theorem fibre_eq_comp (s : Sphere k) : fibre X s = mk.comp (Cover.slice X s) := rfl

@[simp] theorem toProjective_fibre (s : Sphere k) (p : X × X) :
    toProjective X k (fibre X s p) = projection k s := toProjective_mk p.1 p.2 s

/-- A point of the sphere is not its antipode. -/
theorem ne_neg (s : Sphere k) : s ≠ -s := fun h ↦ (projectiveDoubleCover k).free s h.symm

/-- The fibre maps at antipodal points differ by the exchange of the two factors. -/
theorem fibre_neg (s : Sphere k) : fibre X (-s) = (fibre X s).comp .prodSwap :=
  ContinuousMap.ext fun p ↦ mk_swap p.2 p.1 s

theorem fibre_injective (s : Sphere k) : Function.Injective (fibre X s) := by
  rintro ⟨x, y⟩ ⟨x', y'⟩ h
  rcases mk_eq_mk_iff.mp h with ⟨rfl, rfl, -⟩ | ⟨-, -, h⟩
  · rfl
  · exact absurd h (ne_neg s)

/-- The image of `fibre X s` is the fibre of the projection over `[s]`. -/
theorem range_fibre (s : Sphere k) :
    range (fibre X s) = toProjective X k ⁻¹' {projection k s} := by
  ext q
  constructor
  · rintro ⟨p, rfl⟩
    exact toProjective_fibre s p
  · intro hq
    obtain ⟨x, y, t, rfl⟩ := exists_mk q
    rw [mem_preimage, toProjective_mk, mem_singleton_iff] at hq
    rcases (TauCeti.RealProjectiveSpace.mk_eq_mk_iff k t s).mp hq with rfl | rfl
    · exact ⟨(x, y), rfl⟩
    · exact ⟨(y, x), (mk_swap y x s).symm⟩

theorem mapOdd_comp_fibre (g : C(X, Y)) (ι : C(Sphere k, Sphere l)) (hι : ∀ s, ι (-s) = -ι s)
    (s : Sphere k) : (mapOdd g ι hι).comp (fibre X s) = (fibre Y (ι s)).comp (g.prodMap g) :=
  ContinuousMap.ext fun p ↦ mapOdd_mk g ι hι p.1 p.2 s

theorem map_comp_fibre (g : C(X, Y)) (s : Sphere k) :
    (map g).comp (fibre X s) = (fibre Y s).comp (g.prodMap g) :=
  mapOdd_comp_fibre g _ _ s

theorem mapSphere_comp_fibre (ι : C(Sphere k, Sphere l)) (hι : ∀ s, ι (-s) = -ι s)
    (s : Sphere k) : (mapSphere X ι hι).comp (fibre X s) = fibre X (ι s) :=
  mapOdd_comp_fibre (.id X) ι hι s

/-- The fibre maps over points that are joined by a path in the sphere are homotopic. -/
theorem fibre_homotopic_of_joined {s t : Sphere k} (h : Joined s t) :
    (fibre X s).Homotopic (fibre X t) := by
  obtain ⟨γ⟩ := h
  refine ⟨⟨mk.comp ⟨fun p : unitInterval × X × X ↦
    ((p.2.1, p.2.2, γ p.1) : X × X × Sphere k), by fun_prop⟩, fun p ↦ ?_, fun p ↦ ?_⟩⟩
  · exact congrArg (fun t ↦ mk (p.1, p.2, t)) γ.source
  · exact congrArg (fun t ↦ mk (p.1, p.2, t)) γ.target

/-- The sphere `S^{k+1}` is path-connected. -/
theorem pathConnectedSpace_sphere (k : ℕ) : PathConnectedSpace (Sphere (k + 1)) :=
  isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere (by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin, Nat.one_lt_cast]
    omega) 0 zero_le_one)

/-- For `k ≥ 1` any two of the fibre maps are homotopic. -/
theorem fibre_homotopic (s t : Sphere (k + 1)) : (fibre X s).Homotopic (fibre X t) :=
  have := pathConnectedSpace_sphere k
  fibre_homotopic_of_joined (PathConnectedSpace.joined s t)

/-! ### The case `k = 0` -/

/-- The sphere `S⁰` consists of a point and its antipode. -/
theorem sphereZero_eq_or_eq_neg (s t : Sphere 0) : s = t ∨ s = -t :=
  (TauCeti.RealProjectiveSpace.mk_eq_mk_iff 0 s t).mp (Subsingleton.elim _ _)

/-- For `k = 0` the inclusion of a fibre is a homeomorphism of `X × X` onto `(X × X × S⁰)/±`. -/
def homeomorphZero (X : Type) [TopologicalSpace X] (s : Sphere 0) :
    X × X ≃ₜ WreathSquare X 0 :=
  (Equiv.ofBijective (fibre X s) ⟨fibre_injective s, fun q ↦ by
    obtain ⟨x, y, t, rfl⟩ := exists_mk q
    rcases sphereZero_eq_or_eq_neg t s with rfl | rfl
    · exact ⟨(x, y), rfl⟩
    · exact ⟨(y, x), (mk_swap y x s).symm⟩⟩).toHomeomorphOfContinuousOpen (fibre X s).continuous (by
    have : Finite (Sphere 0) := Set.finite_univ_iff.mp ((Set.toFinite {s, -s}).subset
      fun t _ ↦ sphereZero_eq_or_eq_neg t s)
    refine isOpenQuotientMap_mk.isOpenMap.comp fun O hO ↦ ?_
    have : Cover.slice X s '' O =
        (fun p : X × X × Sphere 0 ↦ ((p.1, p.2.1), p.2.2)) ⁻¹' O ×ˢ {s} := by
      ext p
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨hq, rfl⟩
      · rintro ⟨hq, h⟩
        exact ⟨(p.1, p.2.1), hq, congrArg (fun t ↦ ((p.1, p.2.1, t) : X × X × Sphere 0))
          (mem_singleton_iff.mp h).symm⟩
    rw [this]
    exact (hO.prod (isOpen_discrete _)).preimage (by fun_prop))

@[simp] theorem homeomorphZero_apply (s : Sphere 0) (p : X × X) :
    homeomorphZero X s p = fibre X s p := rfl

/-! ### Further properties -/

/-- The space is path-connected if `X` is. -/
instance [PathConnectedSpace X] : PathConnectedSpace (WreathSquare X k) := by
  cases k with
  | zero =>
    obtain ⟨s⟩ := sphere_nonempty 0
    exact (homeomorphZero X s).surjective.pathConnectedSpace (homeomorphZero X s).continuous
  | succ k =>
    have := pathConnectedSpace_sphere k
    have : PathConnectedSpace (Cover X (k + 1)) :=
      inferInstanceAs (PathConnectedSpace (X × X × Sphere (k + 1)))
    exact isOpenQuotientMap_mk.surjective.pathConnectedSpace mk.continuous

instance [SecondCountableTopology X] : SecondCountableTopology (WreathSquare X k) :=
  have : SecondCountableTopology (Cover X k) :=
    inferInstanceAs (SecondCountableTopology (X × X × Sphere k))
  isOpenQuotientMap_mk.secondCountableTopology

/-- If `X` is a point, the projection `WreathSquare X k → ℝP^k` is a homeomorphism. -/
def homeomorphProjective (X : Type) [TopologicalSpace X] [Unique X] (k : ℕ) :
    WreathSquare X k ≃ₜ RP k :=
  have : CompactSpace X := Finite.compactSpace
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective (toProjective X k) (by
    constructor
    · intro p q h
      obtain ⟨x, y, s, rfl⟩ := exists_mk p
      obtain ⟨x', y', t, rfl⟩ := exists_mk q
      rw [toProjective_mk, toProjective_mk] at h
      exact mk_eq_mk_iff.mpr (((TauCeti.RealProjectiveSpace.mk_eq_mk_iff k s t).mp h).imp
        (fun h ↦ ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, h⟩)
        fun h ↦ ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, h⟩)
    · intro q
      obtain ⟨s, rfl⟩ := TauCeti.RealProjectiveSpace.mk_surjective k q
      exact ⟨mk (default, default, s), toProjective_mk _ _ s⟩)) (toProjective X k).continuous

@[simp] theorem homeomorphProjective_apply [Unique X] (p : WreathSquare X k) :
    homeomorphProjective X k p = toProjective X k p := rfl

end WreathSquare

end TopComb
