module

public import TopComb.EquivariantHomotopy.HomotopyRep.OrientationBehaviour
public import TopComb.EquivariantHomotopy.HomotopyRepDegree.ConeDegree
public import TopComb.HomotopyRepresentations.Orientations.SphereJoins

/-!
# The orientation of a join

An orientation of a homotopy `(m - 1)`-sphere `X` is a generator of `H^m(CX, X; ℤ)`. Generators
`ι_n` for the standard spheres `S^{n-1}` are fixed. For orientations of homotopy spheres `X` and
`Y` this file constructs an orientation of the join `X * Y`. It is the only one for which the
degrees of maps are multiplicative under joins and the homeomorphisms
`S^{m-1} * S^{n-1} ≃ S^{m+n-1}` have degree one. The construction is associative. The orientations
of homotopy representations are families of such generators for the fixed sets.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction
open ContinuousMap (HomotopyEquiv)

universe u

namespace TopComb.ConeCohomology

open HomotopySphere PairJoin

/-- The standard sphere in the universe of the spaces. -/
abbrev USphere (n : ℕ) : Type u := ULift.{u} (Model n)

theorem hasIndex_uSphere (n : ℕ) : HasIndex (USphere.{u} n) n := ⟨Homeomorph.ulift.toHomotopyEquiv⟩

/-- The homeomorphism `S^{m-1} * S^{n-1} ≃ S^{m+n-1}`. -/
def uSphereJoin (m n : ℕ) : PairJoin (USphere.{u} m) (USphere.{u} n) ≃ₜ USphere.{u} (m + n) :=
  (PairJoin.congr Homeomorph.ulift Homeomorph.ulift).trans
    ((modelJoin m n).trans Homeomorph.ulift.symm)

variable {X Y Z X' Y' : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [TopologicalSpace X'] [TopologicalSpace Y'] {m n k : ℕ}

/-- The degree of a homeomorphism with oriented spheres and its inverse. -/
theorem coneDegree_mul_symm (a : ConeOrientation X n) (b : ConeOrientation Y n)
    (e : HomotopyEquiv X Y) : coneDegree a b e.toFun * coneDegree b a e.invFun = 1 := by
  rw [mul_comm, ← coneDegree_comp, coneDegree_homotopic a a e.left_inv, coneDegree_id]

/-- Generators of the groups of the standard spheres. -/
abbrev SphereGenerators : Type u := ∀ n : ℕ, ConeOrientation (USphere.{u} n) n

theorem nonempty_sphereGenerators : Nonempty SphereGenerators.{u} :=
  ⟨fun n => (nonempty_equiv_int (hasIndex_uSphere n)).some⟩

variable (ι : SphereGenerators.{u})

/-- A homotopy equivalence with the standard sphere. -/
def chart (hX : HasIndex X m) : HomotopyEquiv X (USphere.{u} m) :=
  hX.some.trans (hasIndex_uSphere m).some.symm

/-- The equivalence of the join with the standard sphere which is given by two equivalences. -/
def joinChart (e : HomotopyEquiv X (USphere.{u} m)) (f : HomotopyEquiv Y (USphere.{u} n)) :
    HomotopyEquiv (PairJoin X Y) (USphere.{u} (m + n)) :=
  (homotopyEquiv e f).trans (uSphereJoin m n).toHomotopyEquiv

/-- Multiplication of an orientation by a unit. -/
def ConeOrientation.unitSMul (ε : ℤˣ) (a : ConeOrientation X n) : ConeOrientation X n :=
  a.trans (LinearEquiv.smulOfUnit ε)

theorem coneDegree_unitSMul (ε : ℤˣ) (a : ConeOrientation X n) (b : ConeOrientation Y n)
    (f : C(X, Y)) : coneDegree (a.unitSMul ε) b f = ε * coneDegree a b f := rfl

/-- **The orientation of a join.** -/
def ConeOrientation.join (hX : HasIndex X m) (hY : HasIndex Y n) (a : ConeOrientation X m)
    (b : ConeOrientation Y n) : ConeOrientation (PairJoin X Y) (m + n) :=
  ConeOrientation.unitSMul
    ((isUnit_coneDegree a (ι m) (chart hX)).unit * (isUnit_coneDegree b (ι n) (chart hY)).unit)
    ((pullEquiv (joinChart (chart hX) (chart hY)) (m + n)).symm.trans (ι (m + n)))

variable {ι}

theorem degree_uSphereJoin_conj (f : C(USphere.{u} m, USphere.{u} m))
    (g : C(USphere.{u} n, USphere.{u} n)) :
    coneDegree (ι (m + n)) (ι (m + n)) (((⟨uSphereJoin m n, Homeomorph.continuous _⟩ : C(_, _)).comp
      (map f g)).comp ⟨(uSphereJoin m n).symm, Homeomorph.continuous _⟩) =
      coneDegree (ι m) (ι m) f * coneDegree (ι n) (ι n) g := by
  rw [coneDegree_self (hasIndex_uSphere _), coneDegree_self (hasIndex_uSphere _),
    coneDegree_self (hasIndex_uSphere _), ← degree_map (hasIndex_uSphere m) (hasIndex_uSphere n)]
  refine (degree_conj _ (uSphereJoin m n).toHomotopyEquiv _ _
    (HomotopyRep.homotopic_of_eq fun x => ?_)).symm
  exact congrArg (fun y => uSphereJoin m n (map f g y)) ((uSphereJoin m n).symm_apply_apply x).symm

theorem coneDegree_pullEquiv (e : HomotopyEquiv X Y) (c : ConeOrientation Y n) :
    coneDegree ((pullEquiv e n).symm.trans c) c e.toFun = 1 := by
  change c ((pullEquiv e n).symm (pullEquiv e n (c.symm 1))) = 1
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]

theorem homotopic_comp_invFun (e : HomotopyEquiv X Y) (f : C(X, Z)) :
    f.Homotopic ((f.comp e.invFun).comp e.toFun) :=
  (ContinuousMap.Homotopic.refl f).comp e.left_inv.symm

theorem joinChart_homotopic (e : HomotopyEquiv X (USphere.{u} m))
    (e' : HomotopyEquiv Y (USphere.{u} n)) (f : C(X, USphere.{u} m)) (g : C(Y, USphere.{u} n)) :
    ((⟨uSphereJoin m n, Homeomorph.continuous _⟩ : C(_, _)).comp (map f g)).Homotopic
      ((((⟨uSphereJoin m n, Homeomorph.continuous _⟩ : C(_, _)).comp
        (map (f.comp e.invFun) (g.comp e'.invFun))).comp
          ⟨(uSphereJoin m n).symm, Homeomorph.continuous _⟩).comp (joinChart e e').toFun) := by
  refine ((ContinuousMap.Homotopic.refl _).comp
    (map_homotopic (homotopic_comp_invFun e f) (homotopic_comp_invFun e' g))).trans ?_
  refine HomotopyRep.homotopic_of_eq fun x => ?_
  have h (y : PairJoin (USphere.{u} m) (USphere.{u} n)) :
      uSphereJoin m n (map (f.comp e.invFun) (g.comp e'.invFun) y) =
        uSphereJoin m n (map (f.comp e.invFun) (g.comp e'.invFun)
          ((uSphereJoin m n).symm (uSphereJoin m n y))) := by
    rw [Homeomorph.symm_apply_apply]
  exact h (map e.toFun e'.toFun x)

/-- The degree of the join of two maps into standard spheres. -/
theorem coneDegree_join_uSphere (hX : HasIndex X m) (hY : HasIndex Y n) (a : ConeOrientation X m)
    (b : ConeOrientation Y n) (f : C(X, USphere.{u} m)) (g : C(Y, USphere.{u} n)) :
    coneDegree (a.join ι hX hY b) (ι (m + n))
      ((⟨uSphereJoin m n, Homeomorph.continuous _⟩ : C(_, _)).comp (map f g)) =
        coneDegree a (ι m) f * coneDegree b (ι n) g := by
  have h₀ : coneDegree (a.join ι hX hY b) (ι (m + n)) (joinChart (chart hX) (chart hY)).toFun =
      coneDegree a (ι m) (chart hX).toFun * coneDegree b (ι n) (chart hY).toFun := by
    rw [ConeOrientation.join, coneDegree_unitSMul, coneDegree_pullEquiv, mul_one, Units.val_mul,
      IsUnit.unit_spec, IsUnit.unit_spec]
  rw [coneDegree_homotopic _ _ (joinChart_homotopic (chart hX) (chart hY) f g),
    coneDegree_comp _ (ι (m + n)), degree_uSphereJoin_conj, h₀,
    coneDegree_homotopic a _ (homotopic_comp_invFun (chart hX) f),
    coneDegree_homotopic b _ (homotopic_comp_invFun (chart hY) g), coneDegree_comp a (ι m),
    coneDegree_comp b (ι n)]
  ring

/-- **Degrees are multiplicative under joins**, for the orientations of joins. -/
theorem coneDegree_join (hX : HasIndex X m) (hY : HasIndex Y n) (hX' : HasIndex X' m)
    (hY' : HasIndex Y' n) (a : ConeOrientation X m) (b : ConeOrientation Y n)
    (a' : ConeOrientation X' m) (b' : ConeOrientation Y' n) (f : C(X, X')) (g : C(Y, Y')) :
    coneDegree (a.join ι hX hY b) (a'.join ι hX' hY' b') (map f g) =
      coneDegree a a' f * coneDegree b b' g := by
  have h₁ := coneDegree_join_uSphere (ι := ι) hX hY a b ((chart hX').toFun.comp f)
    ((chart hY').toFun.comp g)
  have h₂ := coneDegree_join_uSphere (ι := ι) hX' hY' a' b' (chart hX').toFun (chart hY').toFun
  rw [map_comp, ← ContinuousMap.comp_assoc, coneDegree_comp _ (a'.join ι hX' hY' b'), h₂,
    coneDegree_comp a a', coneDegree_comp b b'] at h₁
  have hu := (isUnit_coneDegree a' (ι m) (chart hX')).mul (isUnit_coneDegree b' (ι n) (chart hY'))
  refine hu.mul_left_cancel (h₁.trans ?_)
  ring

/-- The homeomorphism `S^{m-1} * S^{n-1} ≃ S^{m+n-1}` has degree one. -/
theorem coneDegree_uSphereJoin (m n : ℕ) :
    coneDegree ((ι m).join ι (hasIndex_uSphere m) (hasIndex_uSphere n) (ι n)) (ι (m + n))
      ⟨uSphereJoin m n, Homeomorph.continuous _⟩ = 1 := by
  have h := coneDegree_join_uSphere (ι := ι) (hasIndex_uSphere m) (hasIndex_uSphere n) (ι m) (ι n)
    (.id _) (.id _)
  rwa [coneDegree_id, coneDegree_id, mul_one, map_id, ContinuousMap.comp_id] at h

/-- An orientation is determined by the degree of a homotopy equivalence. -/
theorem ConeOrientation.eq_of_coneDegree {a a' : ConeOrientation X n} {b : ConeOrientation Y n}
    (e : HomotopyEquiv X Y) (h : coneDegree a b e.toFun = coneDegree a' b e.toFun) : a = a' := by
  refine LinearEquiv.ext fun x => ?_
  obtain ⟨y, rfl⟩ := (pullEquiv e n).surjective x
  obtain ⟨r, rfl⟩ := b.symm.surjective y
  have h₁ : a (pull e.toFun n (b.symm r)) = r * coneDegree a b e.toFun := by
    rw [pull_symm_apply a, LinearEquiv.apply_symm_apply]
  have h₂ : a' (pull e.toFun n (b.symm r)) = r * coneDegree a' b e.toFun := by
    rw [pull_symm_apply a', LinearEquiv.apply_symm_apply]
  rw [pullEquiv_apply, h₁, h₂, h]

/-- **The orientation of joins is unique**: it is determined by multiplicativity of degrees and the
value for the standard spheres. -/
theorem ConeOrientation.join_unique
    (J : ∀ (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y] (m n : ℕ), HasIndex X m →
      HasIndex Y n → ConeOrientation X m → ConeOrientation Y n →
        ConeOrientation (PairJoin X Y) (m + n))
    (hJ : ∀ (X Y X' Y' : Type u) [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X']
      [TopologicalSpace Y'] (m n : ℕ) (hX : HasIndex X m) (hY : HasIndex Y n)
      (hX' : HasIndex X' m) (hY' : HasIndex Y' n) (a : ConeOrientation X m)
      (b : ConeOrientation Y n) (a' : ConeOrientation X' m) (b' : ConeOrientation Y' n)
      (f : C(X, X')) (g : C(Y, Y')), coneDegree (J X Y m n hX hY a b) (J X' Y' m n hX' hY' a' b')
        (map f g) = coneDegree a a' f * coneDegree b b' g)
    (hι : ∀ m n, coneDegree (J _ _ m n (hasIndex_uSphere m) (hasIndex_uSphere n) (ι m) (ι n))
      (ι (m + n)) ⟨uSphereJoin m n, Homeomorph.continuous _⟩ = 1)
    (hX : HasIndex X m) (hY : HasIndex Y n) (a : ConeOrientation X m) (b : ConeOrientation Y n) :
    J X Y m n hX hY a b = a.join ι hX hY b := by
  refine ConeOrientation.eq_of_coneDegree (b := ι (m + n)) (joinChart (chart hX) (chart hY)) ?_
  refine Eq.trans ?_ (coneDegree_join_uSphere hX hY a b _ _).symm
  refine (coneDegree_comp _ (J _ _ m n (hasIndex_uSphere m) (hasIndex_uSphere n) (ι m) (ι n)) _
    _ _).trans ?_
  exact (congrArg (· * _) (hι m n)).trans ((one_mul _).trans (hJ _ _ _ _ m n _ _ _ _ _ _ _ _ _ _))

/-! ### Associativity -/

/-- An orientation, for an equal index. -/
def ConeOrientation.cast (h : m = n) (a : ConeOrientation X m) : ConeOrientation X n := h ▸ a

theorem coneDegree_cast (h : m = n) (a : ConeOrientation X m) (b : ConeOrientation Y m)
    (f : C(X, Y)) : coneDegree (a.cast h) (b.cast h) f = coneDegree a b f := by subst h; rfl

theorem coneDegree_castModel (h : m = n) : coneDegree ((ι m).cast h) (ι n)
    ⟨fun x : USphere.{u} m => (⟨castModel h x.down⟩ : USphere.{u} n), by fun_prop⟩ = 1 := by
  subst h
  exact coneDegree_id _

/-- **The orientation of joins is associative**: the homeomorphism `(X * Y) * Z ≃ X * (Y * Z)` has
degree one. -/
theorem coneDegree_assoc (hX : HasIndex X m) (hY : HasIndex Y n) (hZ : HasIndex Z k)
    (a : ConeOrientation X m) (b : ConeOrientation Y n) (c : ConeOrientation Z k) :
    coneDegree (((a.join ι hX hY b).join ι (hX.join hY) hZ c).cast (add_assoc m n k))
      (a.join ι hX (hY.join hZ) (b.join ι hY hZ c)) ⟨assoc X Y Z, Homeomorph.continuous _⟩ = 1 := by
  let S := hasIndex_uSphere.{u}
  let e := chart hX
  let f := chart hY
  let g := chart hZ
  let l : ConeOrientation (PairJoin (PairJoin (USphere.{u} m) (USphere n)) (USphere k)) _ :=
    ((ι m).join ι (S m) (S n) (ι n)).join ι ((S m).join (S n)) (S k) (ι k)
  let r : ConeOrientation (PairJoin (USphere.{u} m) (PairJoin (USphere n) (USphere k))) _ :=
    (ι m).join ι (S m) ((S n).join (S k)) ((ι n).join ι (S n) (S k) (ι k))
  -- the standard spheres
  have h₁ : coneDegree l (ι (m + n + k)) ((⟨uSphereJoin (m + n) k, Homeomorph.continuous _⟩ :
      C(_, _)).comp (map ⟨uSphereJoin m n, Homeomorph.continuous _⟩ (.id _))) = 1 := by
    rw [coneDegree_join_uSphere, coneDegree_uSphereJoin, coneDegree_id, mul_one]
  have h₂ : coneDegree r (ι (m + (n + k))) ((⟨uSphereJoin m (n + k), Homeomorph.continuous _⟩ :
      C(_, _)).comp (map (.id _) ⟨uSphereJoin n k, Homeomorph.continuous _⟩)) = 1 := by
    rw [coneDegree_join_uSphere, coneDegree_uSphereJoin, coneDegree_id, mul_one]
  let D : C(PairJoin (PairJoin (USphere.{u} m) (USphere n)) (USphere k),
      PairJoin (PairJoin (Model m) (Model n)) (Model k)) :=
    map (map ⟨ULift.down, continuous_uliftDown⟩ ⟨ULift.down, continuous_uliftDown⟩)
      ⟨ULift.down, continuous_uliftDown⟩
  have h₃ := ((ContinuousMap.Homotopic.refl (⟨ULift.up, continuous_uliftUp⟩ :
    C(Model (m + (n + k)), USphere.{u} (m + (n + k))))).comp (modelJoin_assoc m n k)).comp
      (ContinuousMap.Homotopic.refl D)
  have h₄ : coneDegree (l.cast (add_assoc m n k)) r
      ⟨assoc (USphere.{u} m) (USphere n) (USphere k), Homeomorph.continuous _⟩ = 1 := by
    have h₅ := coneDegree_homotopic (l.cast (add_assoc m n k)) (ι (m + (n + k))) h₃
    have h₆ := coneDegree_comp (l.cast (add_assoc m n k)) ((ι (m + n + k)).cast (add_assoc m n k))
      (ι (m + (n + k))) ⟨fun x : USphere.{u} _ => (⟨castModel (add_assoc m n k) x.down⟩ :
        USphere.{u} _), by fun_prop⟩ ((⟨uSphereJoin (m + n) k, Homeomorph.continuous _⟩ :
          C(_, _)).comp (map ⟨uSphereJoin m n, Homeomorph.continuous _⟩ (.id _)))
    rw [coneDegree_castModel, coneDegree_cast, h₁, mul_one] at h₆
    have h₇ := coneDegree_comp (l.cast (add_assoc m n k)) r (ι (m + (n + k)))
      ((⟨uSphereJoin m (n + k), Homeomorph.continuous _⟩ : C(_, _)).comp
        (map (.id _) ⟨uSphereJoin n k, Homeomorph.continuous _⟩))
      ⟨assoc (USphere.{u} m) (USphere n) (USphere k), Homeomorph.continuous _⟩
    rw [h₂, one_mul] at h₇
    exact h₇.symm.trans (h₅.symm.trans h₆)
  -- naturality
  have hn : (map e.toFun (map f.toFun g.toFun)).comp
      (⟨assoc X Y Z, Homeomorph.continuous _⟩ : C(_, _)) =
        (⟨assoc (USphere.{u} m) (USphere n) (USphere k), Homeomorph.continuous _⟩ : C(_, _)).comp
          (map (map e.toFun f.toFun) g.toFun) := rfl
  have h₈ := congrArg (coneDegree (((a.join ι hX hY b).join ι (hX.join hY) hZ c).cast
    (add_assoc m n k)) r) hn
  rw [coneDegree_comp _ (a.join ι hX (hY.join hZ) (b.join ι hY hZ c)),
    coneDegree_comp _ (l.cast (add_assoc m n k)), h₄, one_mul, coneDegree_cast, coneDegree_join,
    coneDegree_join, coneDegree_join, coneDegree_join, ← mul_assoc] at h₈
  have hu := ((isUnit_coneDegree a (ι m) e).mul (isUnit_coneDegree b (ι n) f)).mul
    (isUnit_coneDegree c (ι k) g)
  exact hu.mul_left_cancel (h₈.trans (mul_one _).symm)

end TopComb.ConeCohomology
