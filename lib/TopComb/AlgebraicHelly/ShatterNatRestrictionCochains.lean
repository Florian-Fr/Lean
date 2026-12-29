module

public import TopComb.AlgebraicHelly.ShatterLinearBicomplex

/-! # Extending nonnegative coefficient cochains by zero

We extend natural-index restriction cochain diagrams to integer degrees
as supported arrays. In degree q the only possible nonzero coordinate
is the natural degree q, so this construction is literally zero in
negative degrees. The differential shifts the coordinate by one.
-/

@[expose] public section
noncomputable section
open CategoryTheory Module
open TopComb.Leray.ShatterKoszul

universe u v w

namespace TopComb.AlgebraicHelly

variable {ι : Type u} {F : Type v} [Field F]

/-- A morphism of integer-index coefficient cochain diagrams. -/
structure ShatterRestrictionCochains.Hom (C C' : ShatterRestrictionCochains.{u,v,w} ι F) where
  /-- The map of diagrams in cochain degree `q`. -/
  app : ∀ q, RestrictionDiagram.Hom (C.D q) (C'.D q)
  comm : ∀ q, (app q).comp (C.d q) = (C'.d q).comp (app (q-1))

/-- A sequence of coefficient cochain diagrams in natural degrees. -/
structure ShatterNatRestrictionCochains (ι : Type u) (F : Type v) [Field F] where
  /-- The diagram in cochain degree `q`. -/
  Dnat : ℕ → RestrictionDiagram.{u,v,w} ι F
  /-- The differential from cochain degree `q` to `q + 1`. -/
  dNat : ∀ q : ℕ, RestrictionDiagram.Hom (Dnat q) (Dnat (q+1))
  dsqNat : ∀ q, (dNat (q+1)).comp (dNat q) = 0

/-- A morphism of natural-index coefficient cochain diagrams. -/
structure ShatterNatRestrictionCochains.Hom (C C' : ShatterNatRestrictionCochains.{u,v,w} ι F) where
  /-- The map of diagrams in cochain degree `q`. -/
  app : ∀ q, RestrictionDiagram.Hom (C.Dnat q) (C'.Dnat q)
  comm : ∀ q, (app (q+1)).comp (C.dNat q) = (C'.dNat q).comp (app q)

namespace ShatterNatRestrictionCochains

variable (C : ShatterNatRestrictionCochains.{u,v,w} ι F)

theorem restrictionHom_ext {D E : RestrictionDiagram.{u,v,w} ι F} {f g : RestrictionDiagram.Hom D E}
    (h : ∀ S, f.app S = g.app S) : f = g := by
  cases f
  cases g
  congr
  ext S x
  exact LinearMap.congr_fun (h S) x

/-- Integer degree q represented by an array supported in its natural coordinate. -/
def integerDegree (q : ℤ) (S : Finset ι) : Submodule F (∀ k : ℕ, (C.Dnat k).V S) where
  carrier := {x | ∀ k : ℕ, (k : ℤ) ≠ q → x k = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro x y hx hy k hk
    change x k + y k = 0
    rw [hx k hk,hy k hk,zero_add]
  smul_mem' := by
    intro a x hx k hk
    change a • x k = 0
    rw [hx k hk,smul_zero]

/-- Support restrictions act coordinatewise on the integer degree. -/
def integerRestriction (q : ℤ) {S T : Finset ι} (h : S ⊆ T) :
    C.integerDegree q S →ₗ[F] C.integerDegree q T where
  toFun x := ⟨fun k => (C.Dnat k).res h (x.1 k),by
    intro k hk
    change (C.Dnat k).res h (x.1 k) = 0
    rw [x.2 k hk,map_zero]⟩
  map_add' x y := by
    apply Subtype.ext
    funext k
    exact map_add ((C.Dnat k).res h) (x.1 k) (y.1 k)
  map_smul' a x := by
    apply Subtype.ext
    funext k
    exact map_smul ((C.Dnat k).res h) a (x.1 k)

/-- The restriction diagram in integer degree q. -/
def integerDiagram (q : ℤ) : RestrictionDiagram.{u,v,w} ι F where
  V S := ModuleCat.of F (C.integerDegree q S)
  res h := C.integerRestriction q h
  res_id S := by
    ext x k
    exact LinearMap.congr_fun ((C.Dnat k).res_id S) (x.1 k)
  res_comp h h' := by
    ext x k
    exact LinearMap.congr_fun ((C.Dnat k).res_comp h h') (x.1 k)

/-- A component of the extended vertical map: its zeroth coordinate is
zero and its successor coordinate is the original cochain differential. -/
def integerDifferentialApp (q : ℤ) (S : Finset ι) :
    C.integerDegree (q-1) S →ₗ[F] C.integerDegree q S where
  toFun x := ⟨fun k => match k with
    | 0 => 0
    | k+1 => (C.dNat k).app S (x.1 k),by
      intro k hk
      cases k with
      | zero => rfl
      | succ k =>
        change (C.dNat k).app S (x.1 k) = 0
        rw [x.2 k (by omega),map_zero]⟩
  map_add' x y := by
    apply Subtype.ext
    funext k
    cases k with
    | zero => exact (zero_add 0).symm
    | succ k => exact map_add ((C.dNat k).app S) (x.1 k) (y.1 k)
  map_smul' a x := by
    apply Subtype.ext
    funext k
    cases k with
    | zero => exact (smul_zero a).symm
    | succ k => exact map_smul ((C.dNat k).app S) a (x.1 k)

/-- The extended differential is a natural map of restriction diagrams. -/
def integerDifferential (q : ℤ) : RestrictionDiagram.Hom (C.integerDiagram (q-1)) (C.integerDiagram q) where
  app S := C.integerDifferentialApp q S
  naturality h x := by
    apply Subtype.ext
    funext k
    cases k with
    | zero => exact ((C.Dnat 0).res h).map_zero.symm
    | succ k => exact (C.dNat k).naturality h (x.1 k)

theorem integerDifferential_sq (q : ℤ) :
    (C.integerDifferential q).comp (C.integerDifferential (q-1)) = 0 := by
  apply restrictionHom_ext
  intro S
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  funext k
  cases k with
  | zero => rfl
  | succ k =>
    cases k with
    | zero => exact ((C.dNat 0).app S).map_zero
    | succ k =>
      have hh := congrArg (fun g : RestrictionDiagram.Hom (C.Dnat k) (C.Dnat (k+2)) => g.app S)
        (C.dsqNat k)
      exact LinearMap.congr_fun hh (x.1 k)

/-- The integer-index extension of a nonnegative cochain diagram. -/
def toInteger : ShatterRestrictionCochains.{u,v,w} ι F where
  D := C.integerDiagram
  d := C.integerDifferential
  dsq := C.integerDifferential_sq

/-- Zero of the extended diagram in negative degree. -/
theorem integerDegree_negative (q : ℤ) (hq : q < 0) (S : Finset ι) :
    Subsingleton (C.integerDegree q S) := by
  refine ⟨fun x y => Subtype.ext ?_⟩
  funext k
  exact (x.2 k (by omega)).trans (y.2 k (by omega)).symm

/-- In nonnegative degree the supported array identifies with the original
coefficient space, not a larger product. -/
def integerDegreeEquiv (k : ℕ) (S : Finset ι) : C.integerDegree k S ≃ₗ[F] (C.Dnat k).V S where
  toFun x := x.1 k
  invFun y := ⟨fun j => if h : j=k then (by subst j; exact y) else 0,by
    intro j hj
    have h : j ≠ k := fun he => hj (by rw [he])
    simp [h]⟩
  left_inv x := by
    apply Subtype.ext
    funext j
    by_cases h : j=k
    · subst j
      simp
    · have hx := x.2 j (by omega)
      simp [h,hx]
  right_inv y := by simp
  map_add' x y := rfl
  map_smul' a x := rfl

end ShatterNatRestrictionCochains

end TopComb.AlgebraicHelly
