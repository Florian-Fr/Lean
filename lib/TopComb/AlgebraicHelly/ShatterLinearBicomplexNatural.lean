module

public import TopComb.AlgebraicHelly.ShatterNatRestrictionCochains
public import TopComb.AlgebraicHelly.ShatterBicomplexNaturality

/-! # Coefficient diagram morphisms on the Koszul spectral sequence -/

@[expose] public section
noncomputable section
open CategoryTheory Module
open TopComb.Leray.ShatterKoszul
universe u v w z

namespace TopComb.AlgebraicHelly

variable {ι : Type u} {F : Type v} [Field F]

namespace ShatterNatRestrictionCochains.Hom

variable {C C' : ShatterNatRestrictionCochains.{u,v,w} ι F} (f : Hom C C')

/-- Extension of a natural-degree stage morphism on the integer coefficients. -/
def integerApp (q : ℤ) (S : Finset ι) : C.integerDegree q S →ₗ[F] C'.integerDegree q S where
  toFun x := ⟨fun k => (f.app k).app S (x.1 k),by
    intro k hk
    change (f.app k).app S (x.1 k) = 0
    rw [x.2 k hk,map_zero]⟩
  map_add' x y := by apply Subtype.ext; funext k; exact map_add _ _ _
  map_smul' a x := by apply Subtype.ext; funext k; exact map_smul ((f.app k).app S) a (x.1 k)

/-- The map of diagrams in the integer cochain degree `q`, zero in negative degrees. -/
def integerDiagramHom (q : ℤ) :
    RestrictionDiagram.Hom (C.integerDiagram q) (C'.integerDiagram q) where
  app S := f.integerApp q S
  naturality h x := by
    apply Subtype.ext
    funext k
    exact (f.app k).naturality h (x.1 k)

/-- The integer-index cochain morphism. -/
def toInteger : ShatterRestrictionCochains.Hom C.toInteger C'.toInteger where
  app := f.integerDiagramHom
  comm q := by
    apply ShatterNatRestrictionCochains.restrictionHom_ext
    intro S
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    funext k
    cases k with
    | zero => exact ((f.app 0).app S).map_zero
    | succ k =>
      have hh := congrArg (fun g : RestrictionDiagram.Hom (C.Dnat k) (C'.Dnat (k+1)) => g.app S)
        (f.comm k)
      exact LinearMap.congr_fun hh (x.1 k)

end ShatterNatRestrictionCochains.Hom

namespace ShatterRestrictionCochains.Hom

variable {C C' : ShatterRestrictionCochains.{u,v,w} ι F}
    (f : Hom C C') {J : Type z} [DecidableEq ι] [Fintype ι] [DecidableEq J] [Fintype J]

/-- The induced map of arrays in all coefficient and exterior degrees. -/
def arrayMap (q : ℤ) : C.Array (J := J) q →ₗ[F] C'.Array (J := J) q where
  toFun x e k := (f.app q).mapLinearKoszulGroup e k (x e k)
  map_add' x y := by funext e k; exact map_add ((f.app q).mapLinearKoszulGroup (J := J) e k) (x e k) (y e k)
  map_smul' a x := by funext e k; exact map_smul ((f.app q).mapLinearKoszulGroup (J := J) e k) a (x e k)

omit [DecidableEq ι] [Fintype ι] [DecidableEq J] [Fintype J] in
@[simp] theorem arrayMap_apply (q : ℤ) (x : C.Array (J := J) q) (e k : ℕ) :
    f.arrayMap q x e k = (f.app q).mapLinearKoszulGroup e k (x e k) := rfl

omit [DecidableEq ι] [Fintype ι] [DecidableEq J] [Fintype J] in
theorem arrayMap_v (q : ℤ) (x : C.Array (J := J) (q-1)) :
    f.arrayMap q (C.arrayV q x) = C'.arrayV q (f.arrayMap (q-1) x) := by
  funext e k
  have hh := congrArg (fun g : RestrictionDiagram.Hom (C.D (q-1)) (C'.D q) =>
    g.mapLinearKoszulGroup (J := J) e k) (f.comm q)
  rw [RestrictionDiagram.Hom.mapLinearKoszulGroup_comp,RestrictionDiagram.Hom.mapLinearKoszulGroup_comp] at hh
  exact LinearMap.congr_fun hh (x e k)

theorem arrayMap_h (b : J → ι → F) (q : ℤ) (x : C.Array (J := J) q) :
    f.arrayMap q (C.arrayH b q x) = C'.arrayH b q (f.arrayMap q x) := by
  funext e k
  cases k with
  | zero => rw [arrayMap_apply,ShatterRestrictionCochains.arrayH_zero,
      ShatterRestrictionCochains.arrayH_zero,map_zero]
  | succ k =>
    rw [arrayMap_apply,ShatterRestrictionCochains.arrayH_succ,
      ShatterRestrictionCochains.arrayH_succ,arrayMap_apply]
    exact (f.app q).mapLinearKoszulD b e k (x (e+1) k)

omit [DecidableEq ι] [Fintype ι] [DecidableEq J] [Fintype J] in
theorem arrayMap_fixed (N : ℕ) (p q : ℤ) {x : C.Array (J := J) q}
    (hx : x ∈ C.FixedGroup J N p q) : f.arrayMap q x ∈ C'.FixedGroup J N p q := by
  intro e k hk
  rw [arrayMap_apply,hx e k hk,map_zero]

variable [CharP F 2]

/-- The morphism of the fixed-total-degree Koszul bicomplexes. -/
def linearKoszulMap (b : J → ι → F) (N : ℕ) :
    ShatterDoubleComplex.Hom (C.linearKoszulBicomplex b N) (C'.linearKoszulBicomplex b N) where
  app p q := (f.arrayMap q).restrict (fun _ hx => f.arrayMap_fixed N p q hx)
  comm_v p q := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact f.arrayMap_v q x.1
  comm_h p q := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact f.arrayMap_h b q x.1

/-- The morphism of finite column-filtration spectral sequences. -/
def linearKoszulSpectralMap (b : J → ι → F) (N : ℕ) :
    (C.linearKoszulBicomplex b N).filtration.spectralSequence ⟶
      (C'.linearKoszulBicomplex b N).filtration.spectralSequence :=
  (f.linearKoszulMap b N).spectralMap

end ShatterRestrictionCochains.Hom

end TopComb.AlgebraicHelly
