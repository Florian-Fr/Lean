module

public import TopComb.AlgebraicHelly.ShatterKoszulGradedAction

/-! # Support filtration on linear Koszul totals

Restriction coefficients admit a finite filtration by the cardinality of
their support. Its successive pieces split over individual supports. We
use supported submodules so that the embeddings and the projections act
on the coefficient coordinates.
-/

@[expose] public section
noncomputable section
open CategoryTheory Module HomologicalComplex Finset
open TopComb.Leray.ShatterKoszul
universe u v w z

namespace TopComb.Leray.ShatterKoszul.RestrictionDiagram

variable {ι : Type u} {F : Type v} [Field F]
variable (V : RestrictionDiagram.{u,v,w} ι F)

/-- A mask of support coefficients, zero at all forbidden supports. -/
def maskCoeff (P : Finset ι → Prop) (S : Finset ι) : Submodule F (V.V S) where
  carrier := {x | ¬ P S → x=0}
  zero_mem' := fun _ => rfl
  add_mem' := by intro x y hx hy h; rw [hx h,hy h,add_zero]
  smul_mem' := by intro c x hx h; rw [hx h,smul_zero]

/-- Project onto a mask at a single support. -/
def maskProject (P : Finset ι → Prop) (S : Finset ι) :
    V.V S →ₗ[F] V.maskCoeff P S := by
  classical
  exact {toFun := fun x => ⟨if P S then x else 0,fun h => ite_eq_right h⟩
         map_add' := by intro x y; apply Subtype.ext; by_cases h : P S <;> simp [h]
         map_smul' := by intro c x; apply Subtype.ext; by_cases h : P S <;> simp [h]}

theorem maskProject_pos {P : Finset ι → Prop} {S : Finset ι}
    (h : P S) (x : V.V S) : (V.maskProject P S x).1=x := by
  classical
  exact ite_eq_left h

theorem maskProject_neg {P : Finset ι → Prop} {S : Finset ι}
    (h : ¬ P S) (x : V.V S) : (V.maskProject P S x).1=0 := by
  classical
  exact ite_eq_right h

theorem maskProject_self (P : Finset ι → Prop) (S : Finset ι) (x : V.maskCoeff P S) :
    V.maskProject P S x.1=x := by
  apply Subtype.ext
  by_cases h : P S
  · exact V.maskProject_pos h _
  · rw [V.maskProject_neg h,x.2 h]

/-- A restriction diagram masked by an order-convex set of supports. -/
def masked (P : Finset ι → Prop)
    (hP : ∀ ⦃A B C : Finset ι⦄, A ⊆ B → B ⊆ C → P A → P C → P B) :
    RestrictionDiagram.{u,v,w} ι F where
  V S := ModuleCat.of F (V.maskCoeff P S)
  res {A B} h := (V.maskProject P B).comp ((V.res h).comp (V.maskCoeff P A).subtype)
  res_id A := by
    apply LinearMap.ext
    intro x
    change V.maskProject P A (V.res (Subset.refl A) x.1) = x
    rw [V.res_refl_apply,V.maskProject_self]
  res_comp {A B C} h h' := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (V.maskProject P C (V.res h' (V.maskProject P B (V.res h x.1)).1)).1 =
      (V.maskProject P C (V.res (h.trans h') x.1)).1
    by_cases hc : P C
    · rw [V.maskProject_pos hc,V.maskProject_pos hc]
      by_cases ha : P A
      · rw [V.maskProject_pos (hP h h' ha hc),V.res_comp_apply]
      · rw [x.2 ha,map_zero,map_zero,map_zero]
        change V.res h' 0 = 0
        exact map_zero _
    · rw [V.maskProject_neg hc,V.maskProject_neg hc]

variable {V} {W : RestrictionDiagram.{u,v,w} ι F}

/-- Coefficient morphisms restrict to the same support mask. -/
def Hom.masked (f : V.Hom W) (P : Finset ι → Prop)
    (hP : ∀ ⦃A B C : Finset ι⦄, A ⊆ B → B ⊆ C → P A → P C → P B) :
    (V.masked P hP).Hom (W.masked P hP) where
  app S := (f.app S).restrict (fun x hx h => by rw [hx h,map_zero])
  naturality {A B} h x := by
    apply Subtype.ext
    change f.app B (V.maskProject P B (V.res h x.1)).1 =
      (W.maskProject P B (W.res h (f.app A x.1))).1
    by_cases hb : P B
    · rw [V.maskProject_pos hb,W.maskProject_pos hb,f.naturality]
    · rw [V.maskProject_neg hb,W.maskProject_neg hb,map_zero]

end TopComb.Leray.ShatterKoszul.RestrictionDiagram

namespace TopComb.AlgebraicHelly.ShatterRestrictionCochains

variable {ι : Type u} {F : Type v} [Field F]
variable (C : ShatterRestrictionCochains.{u,v,w} ι F)

/-- Coefficient cochains restricted to an order-convex support mask. -/
def masked (P : Finset ι → Prop)
    (hP : ∀ ⦃A B C : Finset ι⦄, A ⊆ B → B ⊆ C → P A → P C → P B) :
    ShatterRestrictionCochains.{u,v,w} ι F where
  D q := (C.D q).masked P hP
  d q := (C.d q).masked P hP
  dsq q := by
    apply ShatterNatRestrictionCochains.restrictionHom_ext
    intro S
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (C.d q).app S ((C.d (q-1)).app S x.1) = 0
    have h := congrArg (fun f : (C.D (q-1-1)).Hom (C.D q) => f.app S) (C.dsq q)
    exact LinearMap.congr_fun h x.1

/-- The support-cardinality filtration. -/
def supportAtLeast (k : ℕ) := C.masked (fun S => k≤S.card)
  (by intro A B D h _ hA _; exact hA.trans (card_le_card h))

/-- One successive-piece support, with zero coefficients elsewhere. -/
def localSupport (S : Finset ι) := C.masked (fun T => T=S) (by
  intro A B D h₁ h₂ hA hD
  subst A; subst D
  exact Subset.antisymm h₂ h₁)

end TopComb.AlgebraicHelly.ShatterRestrictionCochains

namespace TopComb.Leray.ShatterKoszul.RestrictionDiagram

variable {ι : Type u} {F : Type v} [Field F]
variable (V : RestrictionDiagram.{u,v,w} ι F)
variable {P Q : Finset ι → Prop}
variable (hP : ∀ ⦃A B C : Finset ι⦄, A ⊆ B → B ⊆ C → P A → P C → P B)
variable (hQ : ∀ ⦃A B C : Finset ι⦄, A ⊆ B → B ⊆ C → Q A → Q C → Q B)

/-- The mask-to-mask coordinate projection is natural under the stated
compatibility on intervals of the support poset. -/
def maskMap (hPQ : ∀ ⦃A B : Finset ι⦄, A ⊆ B → P A → Q B → (P B ↔ Q A)) :
    (V.masked P hP).Hom (V.masked Q hQ) where
  app S := (V.maskProject Q S).comp (V.maskCoeff P S).subtype
  naturality {A B} h x := by
    apply Subtype.ext
    change (V.maskProject Q B (V.maskProject P B (V.res h x.1)).1).1 =
      (V.maskProject Q B (V.res h (V.maskProject Q A x.1).1)).1
    by_cases hb : Q B
    · rw [V.maskProject_pos hb,V.maskProject_pos hb]
      by_cases ha : P A
      · by_cases hp : P B
        · rw [V.maskProject_pos hp,V.maskProject_pos ((hPQ h ha hb).mp hp)]
        · rw [V.maskProject_neg hp,V.maskProject_neg (fun hq => hp ((hPQ h ha hb).mpr hq)),map_zero]
      · rw [x.2 ha,map_zero,map_zero,map_zero]
        change (0 : V.V B) = V.res h 0
        rw [map_zero]
    · rw [V.maskProject_neg hb,V.maskProject_neg hb]

/-- A monotone support mask embeds into the original diagram. -/
def maskInclusion (hmono : ∀ ⦃A B : Finset ι⦄, A ⊆ B → P A → P B) :
    (V.masked P hP).Hom V where
  app S := (V.maskCoeff P S).subtype
  naturality {A B} h x := by
    change (V.maskProject P B (V.res h x.1)).1=V.res h x.1
    by_cases ha : P A
    · exact V.maskProject_pos (hmono h ha) _
    · rw [x.2 ha,map_zero,map_zero]
      rfl

end TopComb.Leray.ShatterKoszul.RestrictionDiagram

namespace TopComb.AlgebraicHelly.ShatterRestrictionCochains

variable {ι : Type u} {F : Type v} [Field F]
variable (C : ShatterRestrictionCochains.{u,v,w} ι F)
variable {P Q : Finset ι → Prop}
variable (hP : ∀ ⦃A B C : Finset ι⦄, A ⊆ B → B ⊆ C → P A → P C → P B)
variable (hQ : ∀ ⦃A B C : Finset ι⦄, A ⊆ B → B ⊆ C → Q A → Q C → Q B)

/-- The map between two masked parts of a diagram. -/
def maskMap (hPQ : ∀ ⦃A B : Finset ι⦄, A ⊆ B → P A → Q B → (P B ↔ Q A)) :
    Hom (C.masked P hP) (C.masked Q hQ) where
  app q := (C.D q).maskMap hP hQ hPQ
  comm q := by
    apply ShatterNatRestrictionCochains.restrictionHom_ext
    intro S
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change ((C.D q).maskProject Q S ((C.d q).app S x.1)).1 =
      (C.d q).app S (((C.D (q-1)).maskProject Q S x.1).1)
    by_cases h : Q S
    · rw [(C.D q).maskProject_pos h,(C.D (q-1)).maskProject_pos h]
    · rw [(C.D q).maskProject_neg h,(C.D (q-1)).maskProject_neg h,map_zero]

/-- The inclusion of the part of a diagram on an upward closed set of supports. -/
def maskInclusion (hmono : ∀ ⦃A B : Finset ι⦄, A ⊆ B → P A → P B) :
    Hom (C.masked P hP) C where
  app q := (C.D q).maskInclusion hP hmono
  comm q := by
    apply ShatterNatRestrictionCochains.restrictionHom_ext
    intro S
    rfl

/-- Natural inclusion of adjacent support filtration levels. -/
def supportSuccMap (k : ℕ) : Hom (C.supportAtLeast (k+1)) (C.supportAtLeast k) :=
  C.maskMap _ _ (by
    intro A B h ha hb
    have hcard := card_le_card h
    constructor <;> intro <;> omega)

/-- Natural projection onto one support in the associated graded piece. -/
def supportLocalMap (k : ℕ) (S : Finset ι) (hS : S.card=k) :
    Hom (C.supportAtLeast k) (C.localSupport S) :=
  C.maskMap _ _ (by
    intro A B h ha hb
    change B=S at hb
    subst B
    have he := eq_of_subset_of_card_le h (by omega)
    subst A
    simp [hS])

/-- Level zero of the support filtration maps to the whole diagram. -/
def supportZeroMap : Hom (C.supportAtLeast 0) C :=
  C.maskInclusion _ (by intros; exact Nat.zero_le _)

end TopComb.AlgebraicHelly.ShatterRestrictionCochains

namespace TopComb.AlgebraicHelly.ShatterRestrictionCochains

variable {ι : Type u} [DecidableEq ι] [Fintype ι] {F : Type v} [Field F] [CharP F 2]
variable {J : Type z} [DecidableEq J] [Fintype J]
variable {C C' : ShatterRestrictionCochains.{u,v,w} ι F}

/-- A map on the underlying graded coordinates need not be natural to
give a linear map of homogeneous groups. -/
def coordinateGroupMap (f : ∀ q S, (C.D q).V S →ₗ[F] (C'.D q).V S)
    (q : ℤ) (e k : ℕ) : (C.D q).LinearKoszulGroup J e k →ₗ[F] (C'.D q).LinearKoszulGroup J e k where
  toFun x := ⟨fun I a => f q a.val.support (x.1 I a),by
    intro I hI
    funext a
    change f q a.val.support (x.1 I a) = 0
    rw [x.2 I hI]
    exact map_zero _⟩
  map_add' x y := by
    apply Subtype.ext
    funext I a
    exact map_add _ _ _
  map_smul' c x := by
    apply Subtype.ext
    funext I a
    exact map_smul (f q a.val.support) c _

/-- The map on the bidegree `(p, q)` of the Koszul bicomplexes induced by linear maps of
coefficients. -/
def coordinateFixedMap (f : ∀ q S, (C.D q).V S →ₗ[F] (C'.D q).V S)
    (N : ℕ) (p q : ℤ) : C.FixedGroup J N p q →ₗ[F] C'.FixedGroup J N p q where
  toFun x := ⟨fun e k => coordinateGroupMap (J := J) f q e k (x.1 e k),by
    intro e k h
    change coordinateGroupMap (J := J) f q e k (x.1 e k) = 0
    rw [x.2 e k h,map_zero]⟩
  map_add' x y := by apply Subtype.ext; funext e k; exact map_add _ _ _
  map_smul' c x := by
    apply Subtype.ext
    funext e k
    exact map_smul (coordinateGroupMap (J := J) f q e k) c (x.1 e k)

/-- Coordinatewise lifting of the underlying diagonals, without asserting
that the chosen lifts commute with the horizontal differential. -/
def coordinateTotalMap (f : ∀ q S, (C.D q).V S →ₗ[F] (C'.D q).V S)
    (b : J → ι → F) (N : ℕ) (n : ℤ) :
    (C.linearKoszulBicomplex b N).Diag n →ₗ[F] (C'.linearKoszulBicomplex b N).Diag n where
  toFun x := ⟨fun p q => coordinateFixedMap (J := J) f N p q (x.1 p q),by
    intro p q h
    change coordinateFixedMap (J := J) f N p q (x.1 p q)=0
    have hx : x.1 p q = (0 : C.FixedGroup J N p q) := x.2 p q h
    rw [hx,map_zero]⟩
  map_add' x y := by apply Subtype.ext; funext p q; exact map_add _ _ _
  map_smul' c x := by
    apply Subtype.ext
    funext p q
    exact map_smul (coordinateFixedMap (J := J) f N p q) c (x.1 p q)

theorem coordinateTotalMap_apply (f : ∀ q S, (C.D q).V S →ₗ[F] (C'.D q).V S)
    (b : J → ι → F) (N : ℕ) (n : ℤ) (x : (C.linearKoszulBicomplex b N).Diag n)
    (p q : ℤ) (e k : ℕ) (I : Finset J) (a : RestrictionDiagram.DegreeExponent (ι := ι) k) :
    (((coordinateTotalMap f b N n x).1 p q).1 e k).1 I a =
      f q a.val.support (((x.1 p q).1 e k).1 I a) := rfl

/-- On morphisms the coordinate map is the total cochain map. -/
theorem coordinateTotalMap_eq (f : Hom C C') (b : J → ι → F) (N : ℕ) (n : ℤ) :
    coordinateTotalMap (fun q S => (f.app q).app S) b N n =
      ((f.linearKoszulMap b N).totalMap.f n).hom := by
  apply LinearMap.ext
  intro x
  rfl

/-- Equality on all support coordinates detects equality of total cochains. -/
theorem totalCoordinate_ext (b : J → ι → F) (N : ℕ) (n : ℤ)
    {x y : (C.linearKoszulBicomplex b N).Diag n}
    (h : ∀ (p q : ℤ) (e k : ℕ) (I : Finset J)
      (a : RestrictionDiagram.DegreeExponent (ι := ι) k),
      (((x.1 p q).1 e k).1 I a) = (((y.1 p q).1 e k).1 I a)) : x=y := by
  apply Subtype.ext
  funext p q
  apply Subtype.ext
  funext e k
  apply Subtype.ext
  funext I a
  exact h p q e k I a

end TopComb.AlgebraicHelly.ShatterRestrictionCochains

namespace TopComb.AlgebraicHelly.ShatterRestrictionCochains

variable {ι : Type u} [DecidableEq ι] [Fintype ι] {F : Type v} [Field F] [CharP F 2]
variable {J : Type z} [DecidableEq J] [Fintype J]
variable (C : ShatterRestrictionCochains.{u,v,w} ι F)
variable (b : J → ι → F) (N : ℕ)

/-- The Koszul total complex of the part with supports of cardinality at least `k`. -/
abbrev supportTotal (k : ℕ) := ((C.supportAtLeast k).linearKoszulBicomplex b N).total

/-- The Koszul total complex of the part with support `S`. -/
abbrev localTotal (S : Finset ι) := ((C.localSupport S).linearKoszulBicomplex b N).total

/-- The map of total complexes from level `k + 1` to level `k` of the support filtration. -/
def supportSuccTotal (k : ℕ) : C.supportTotal b N (k+1) ⟶ C.supportTotal b N k :=
  ((C.supportSuccMap k).linearKoszulMap b N).totalMap

/-- The projection of total complexes onto the part with support `S`. -/
def supportLocalTotal (k : ℕ) (S : Finset ι) (hS : S.card=k) :
    C.supportTotal b N k ⟶ C.localTotal b N S :=
  ((C.supportLocalMap k S hS).linearKoszulMap b N).totalMap

/-- The map of total complexes from level zero of the support filtration. -/
def supportZeroTotal :
    C.supportTotal b N 0 ⟶ (C.linearKoszulBicomplex b N).total :=
  (C.supportZeroMap.linearKoszulMap b N).totalMap

/-- A degreewise lift from an individual support into a filtration level.
This is not asserted to be a cochain map. -/
def localLift (k : ℕ) (S : Finset ι) (n : ℤ) :
    (C.localTotal b N S).X n →ₗ[F] (C.supportTotal b N k).X n :=
  coordinateTotalMap (fun q T => ((C.D q).maskProject (fun U => k≤U.card) T).comp
    ((C.D q).maskCoeff (fun U => U=S) T).subtype) b N n

/-- Degreewise lift from level k to the next filtration level. -/
def succLift (k : ℕ) (n : ℤ) :
    (C.supportTotal b N k).X n →ₗ[F] (C.supportTotal b N (k+1)).X n :=
  coordinateTotalMap (fun q T => ((C.D q).maskProject (fun U => k+1≤U.card) T).comp
    ((C.D q).maskCoeff (fun U => k≤U.card) T).subtype) b N n

/-- The degreewise lift to level zero. -/
def zeroLift (n : ℤ) : (C.linearKoszulBicomplex b N).total.X n →ₗ[F] (C.supportTotal b N 0).X n :=
  coordinateTotalMap (fun q T => (C.D q).maskProject (fun U => 0≤U.card) T) b N n

theorem supportLocalTotal_localLift (k : ℕ) (S T : Finset ι) (hS : S.card=k) (hT : T.card=k)
    (n : ℤ) (x : (C.localTotal b N S).X n) :
    (C.supportLocalTotal b N k T hT).f n (C.localLift b N k S n x) =
      if h : S=T then (by subst T; exact x) else 0 := by
  by_cases h : S=T
  · subst T
    rw [dite_eq_left rfl]
    apply totalCoordinate_ext b N n
    intro p q e l I a
    apply Subtype.ext
    change ((C.D q).maskProject (fun U => U=S) a.val.support
      (((C.D q).maskProject (fun U => k≤U.card) a.val.support
        ((((x.1 p q).1 e l).1 I a).1)).1)).1 =
      ((((x.1 p q).1 e l).1 I a).1)
    by_cases ha : a.val.support=S
    · rw [(C.D q).maskProject_pos (P := fun U => U=S) (S := a.val.support) ha,(C.D q).maskProject_pos (P := fun U => k≤U.card) (S := a.val.support) (show k≤a.val.support.card by rw [ha,hS])]
    · rw [(C.D q).maskProject_neg (P := fun U => U=S) (S := a.val.support) ha,(((x.1 p q).1 e l).1 I a).2 ha]
  · rw [dite_eq_right h]
    apply totalCoordinate_ext b N n
    intro p q e l I a
    apply Subtype.ext
    change ((C.D q).maskProject (fun U => U=T) a.val.support
      (((C.D q).maskProject (fun U => k≤U.card) a.val.support
        ((((x.1 p q).1 e l).1 I a).1)).1)).1 = 0
    by_cases ha : a.val.support=T
    · rw [(C.D q).maskProject_pos (P := fun U => U=T) (S := a.val.support) ha,(((x.1 p q).1 e l).1 I a).2
        (fun hh => h (hh.symm.trans ha)),map_zero]
      rfl
    · exact (C.D q).maskProject_neg (P := fun U => U=T) (S := a.val.support) ha _

theorem supportSuccTotal_injective (k : ℕ) (n : ℤ) :
    Function.Injective ((C.supportSuccTotal b N k).f n) := by
  intro x y h
  apply totalCoordinate_ext b N n
  intro p q e l I a
  apply Subtype.ext
  have he := congrArg (fun z : (C.supportTotal b N k).X n =>
    ((((z.1 p q).1 e l).1 I a).1)) h
  change ((C.D q).maskProject (fun U => k≤U.card) a.val.support
    ((((x.1 p q).1 e l).1 I a).1)).1 =
      ((C.D q).maskProject (fun U => k≤U.card) a.val.support
    ((((y.1 p q).1 e l).1 I a).1)).1 at he
  by_cases ha : k≤a.val.support.card
  · rwa [(C.D q).maskProject_pos ha,(C.D q).maskProject_pos ha] at he
  · rw [(((x.1 p q).1 e l).1 I a).2 (by intro h; exact ha (by omega)),
      (((y.1 p q).1 e l).1 I a).2 (by intro h; exact ha (by omega))]

theorem supportSuccTotal_succLift_of_local_zero (k : ℕ) (n : ℤ)
    (x : (C.supportTotal b N k).X n)
    (hx : ∀ S hS, (C.supportLocalTotal b N k S hS).f n x=0) :
    (C.supportSuccTotal b N k).f n (C.succLift b N k n x)=x := by
  apply totalCoordinate_ext b N n
  intro p q e l I a
  apply Subtype.ext
  change ((C.D q).maskProject (fun U => k≤U.card) a.val.support
    (((C.D q).maskProject (fun U => k+1≤U.card) a.val.support
      ((((x.1 p q).1 e l).1 I a).1)).1)).1 =
    ((((x.1 p q).1 e l).1 I a).1)
  by_cases ha : k+1≤a.val.support.card
  · rw [(C.D q).maskProject_pos (P := fun U => k+1≤U.card) (S := a.val.support) ha,(C.D q).maskProject_pos (P := fun U => k≤U.card) (S := a.val.support) (show k≤a.val.support.card by omega)]
  · rw [(C.D q).maskProject_neg (P := fun U => k+1≤U.card) (S := a.val.support) ha,map_zero]
    change 0=((((x.1 p q).1 e l).1 I a).1)
    by_cases hk : k≤a.val.support.card
    · have he : a.val.support.card=k := by omega
      have hh := congrArg (fun z : (C.localTotal b N a.val.support).X n =>
        ((((z.1 p q).1 e l).1 I a).1)) (hx _ he)
      change ((C.D q).maskProject (fun U => U=a.val.support) a.val.support
        ((((x.1 p q).1 e l).1 I a).1)).1=0 at hh
      rw [(C.D q).maskProject_pos (P := fun U => U=a.val.support) (S := a.val.support) rfl] at hh
      exact hh.symm
    · exact ((((x.1 p q).1 e l).1 I a).2 hk).symm

theorem supportZeroTotal_injective (n : ℤ) :
    Function.Injective ((C.supportZeroTotal b N).f n) := by
  intro x y h
  apply totalCoordinate_ext b N n
  intro p q e l I a
  apply Subtype.ext
  exact congrArg (fun z : (C.linearKoszulBicomplex b N).total.X n =>
    (((z.1 p q).1 e l).1 I a)) h

theorem supportZeroTotal_zeroLift (n : ℤ) (x : (C.linearKoszulBicomplex b N).total.X n) :
    (C.supportZeroTotal b N).f n (C.zeroLift b N n x)=x := by
  apply totalCoordinate_ext b N n
  intro p q e l I a
  exact (C.D q).maskProject_pos (P := fun U => 0≤U.card) (S := a.val.support) (Nat.zero_le _) _

end TopComb.AlgebraicHelly.ShatterRestrictionCochains

namespace TopComb.AlgebraicHelly

variable {F : Type v} [Field F]

/-- Exactness at the indicated degree is the statement that every
cocycle is a coboundary. -/
theorem shatter_homology_subsingleton_iff (K : CochainComplex (ModuleCat.{w} F) ℤ) (n : ℤ) :
    Subsingleton (K.homology n) ↔ ∀ x : K.X n, K.d n (n+1) x=0 →
      ∃ y : K.X (n-1), K.d (n-1) n y=x := by
  rw [← ModuleCat.isZero_iff_subsingleton,← HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff' K (n-1) n (n+1) (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  rfl

namespace ShatterRestrictionCochains

variable {ι : Type u} [DecidableEq ι] [Fintype ι] [CharP F 2]
variable {J : Type z} [DecidableEq J] [Fintype J]
variable (C : ShatterRestrictionCochains.{u,v,w} ι F)
variable (b : J → ι → F) (N : ℕ)

/-- Acyclicity at one degree propagates across the support
filtration when every individual-support quotient at this level is
acyclic. -/
theorem supportTotal_exact_step (k : ℕ) (n : ℤ)
    (hnext : Subsingleton ((C.supportTotal b N (k+1)).homology n))
    (hlocal : ∀ S : Finset ι, S.card=k → Subsingleton ((C.localTotal b N S).homology n)) :
    Subsingleton ((C.supportTotal b N k).homology n) := by
  classical
  rw [shatter_homology_subsingleton_iff]
  intro x hx
  let A := C.supportTotal b N k
  let T := {S : Finset ι // S.card=k}
  let f (S : T) := C.supportLocalTotal b N k S.1 S.2
  have hcycle (S : T) : (C.localTotal b N S.1).d n (n+1) ((f S).f n x)=0 := by
    rw [Hom.comm_apply,hx,map_zero]
  have hfill (S : T) := (shatter_homology_subsingleton_iff _ n).mp (hlocal S.1 S.2) _ (hcycle S)
  choose y hy using hfill
  let Y : A.X (n-1) := ∑ S : T, C.localLift b N k S.1 (n-1) (y S)
  have hY (S : T) : (f S).f (n-1) Y=y S := by
    dsimp [Y]
    rw [map_sum,Finset.sum_eq_single S]
    · exact (C.supportLocalTotal_localLift b N k S.1 S.1 S.2 S.2 (n-1) (y S)).trans (by simp)
    · intro T' _ hne
      have ht : T'.1 ≠ S.1 := fun he => hne (Subtype.ext he)
      exact (C.supportLocalTotal_localLift b N k T'.1 S.1 T'.2 S.2 (n-1) (y T')).trans
        (dite_eq_right ht)
    · intro hh
      exact (hh (mem_univ S)).elim
  let z : A.X n := x - A.d (n-1) n Y
  have hz : A.d n (n+1) z=0 := by
    dsimp [z]
    rw [map_sub,hx,← ModuleCat.comp_apply,HomologicalComplex.d_comp_d]
    simp
  have hzlocal (S : Finset ι) (hS : S.card=k) : (C.supportLocalTotal b N k S hS).f n z=0 := by
    change (f ⟨S,hS⟩).f n (x-A.d (n-1) n Y)=0
    rw [map_sub,← Hom.comm_apply,hY,hy,sub_self]
  let g := C.supportSuccTotal b N k
  let z' := C.succLift b N k n z
  have hgz : g.f n z'=z := C.supportSuccTotal_succLift_of_local_zero b N k n z hzlocal
  have hz' : (C.supportTotal b N (k+1)).d n (n+1) z'=0 := by
    apply C.supportSuccTotal_injective b N k (n+1)
    rw [map_zero,← Hom.comm_apply,hgz,hz]
  obtain ⟨w,hw⟩ := (shatter_homology_subsingleton_iff _ n).mp hnext _ hz'
  refine ⟨Y+g.f (n-1) w,?_⟩
  change A.d (n-1) n (Y+g.f (n-1) w)=x
  rw [map_add,Hom.comm_apply,hw,hgz]
  dsimp [z]
  abel

/-- No coefficient is present above the support-cardinality bound. -/
theorem supportTotal_exact_above (t : ℕ) (n : ℤ)
    (h : ∀ q S, t<S.card → Subsingleton ((C.D q).V S)) :
    Subsingleton ((C.supportTotal b N (t+1)).homology n) := by
  rw [shatter_homology_subsingleton_iff]
  intro x hx
  refine ⟨0,?_⟩
  rw [map_zero]
  symm
  apply totalCoordinate_ext b N n
  intro p q e l I a
  apply Subtype.ext
  by_cases ha : t+1≤a.val.support.card
  · exact @Subsingleton.elim _ (h q a.val.support (by omega)) _ _
  · exact (((x.1 p q).1 e l).1 I a).2 ha

/-- Finite support filtration: actual local Koszul cohomology vanishing
implies the same vanishing on the full Koszul total. -/
theorem linearKoszulTotal_exact_of_localSupports (t : ℕ) (n : ℤ)
    (h : ∀ q S, t<S.card → Subsingleton ((C.D q).V S))
    (hlocal : ∀ S : Finset ι, S.card≤t → Subsingleton ((C.localTotal b N S).homology n)) :
    Subsingleton ((C.linearKoszulBicomplex b N).total.homology n) := by
  have hh : ∀ m : ℕ, m≤t+1 → Subsingleton ((C.supportTotal b N (t+1-m)).homology n) := by
    intro m
    induction m with
    | zero =>
      intro _
      simpa only [Nat.sub_zero] using C.supportTotal_exact_above b N t n h
    | succ m ih =>
      intro hm
      have he : t+1-m = t+1-(m+1)+1 := by omega
      have hnext := ih (by omega)
      rw [he] at hnext
      exact C.supportTotal_exact_step b N _ n hnext (fun S hS => hlocal S (by omega))
  have hz := hh (t+1) le_rfl
  rw [Nat.sub_self] at hz
  rw [shatter_homology_subsingleton_iff] at hz ⊢
  intro x hx
  let x' := C.zeroLift b N n x
  let g := C.supportZeroTotal b N
  have hg : g.f n x'=x := C.supportZeroTotal_zeroLift b N n x
  have hcyc : (C.supportTotal b N 0).d n (n+1) x'=0 := by
    apply C.supportZeroTotal_injective b N (n+1)
    rw [map_zero,← Hom.comm_apply,hg,hx]
  obtain ⟨y,hy⟩ := hz x' hcyc
  refine ⟨g.f (n-1) y,?_⟩
  rw [Hom.comm_apply,hy,hg]

end ShatterRestrictionCochains
end TopComb.AlgebraicHelly

namespace TopComb.AlgebraicHelly.ShatterRestrictionCochains

variable {ι : Type u} [DecidableEq ι] [Fintype ι] {F : Type v} [Field F] [CharP F 2]
variable {J : Type z} [DecidableEq J] [Fintype J]
variable (C : ShatterRestrictionCochains.{u,v,w} ι F)

omit [CharP F 2] in
theorem localSupport_linearMul_eq_zero (S : Finset ι) (q : ℤ) (c : ι → F)
    (hc : ∀ i ∈ S, c i=0) (k : ℕ) (x : ((C.localSupport S).D q).DegreeCoefficients k) :
    ((C.localSupport S).D q).linearMul c k x=0 := by
  rw [RestrictionDiagram.linearMul_apply]
  apply sum_eq_zero
  intro i _
  by_cases hi : i∈S
  · rw [hc i hi,zero_smul]
  · have hv : ((C.localSupport S).D q).variableMul i k x=0 := by
      funext a
      apply Subtype.ext
      by_cases ha : a.val.support=S
      · have hzero : ¬0<a.val i := by
          intro hn
          exact hi (ha ▸ Finsupp.mem_support_iff.mpr (Nat.ne_of_gt hn))
        rw [RestrictionDiagram.variableMul_apply,dite_eq_right hzero]
        rfl
      · exact (((C.localSupport S).D q).variableMul i k x a).2 ha
    rw [hv,smul_zero]

/-- A form vanishing on the chosen support acts as zero on the entire
local Koszul total, before passing to cohomology. -/
theorem localSupport_linearKoszulMul_eq_zero (S : Finset ι) (b : J → ι → F) (c : ι → F)
    (hc : ∀ i ∈ S, c i=0) (N : ℕ) :
    ((C.localSupport S).linearKoszulMul b c N).totalMap=0 := by
  ext n : 2
  apply LinearMap.ext
  intro x
  apply totalCoordinate_ext b (N+1) n
  intro p q e k I a
  cases k with
  | zero => rfl
  | succ k =>
    change ((C.localSupport S).D q).linearMul c k
      ((((x.1 p q).1 e k).1 I)) a=0
    rw [C.localSupport_linearMul_eq_zero S q c hc k]
    rfl

end TopComb.AlgebraicHelly.ShatterRestrictionCochains
