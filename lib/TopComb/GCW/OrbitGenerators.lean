module

public import TopComb.GCW.OrbitCohomology

/-!
# Generators of families of disks

The zeroth homology of a discrete label space has its basis of points.
Using the interval suspension in each coordinate gives a compatible
orientation on every disk. In particular, changing labels takes the
generator of a disk to the generator with the new label.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti AlgebraicTopology Set Topology

namespace TopComb.DiskFamily

variable (R : Type) [CommRing R] (T : Type) [TopologicalSpace T]

/-- Homology of the ambient space in degree zero. -/
abbrev rootModule : ModuleCat.{0} R :=
  ((singularHomologyFunctor.{0,0,1} (ModuleCat.{0} R) 0).obj (ModuleCat.of R R)).obj
    (TopCat.of (CubeDisk 0 × T))

/-- Inclusion of a single zero-dimensional disk. -/
def pointClass (x : T) : ModuleCat.of R R ⟶ rootModule R T :=
  singularHomology₀Section (ModuleCat.of R R) (X := TopCat.of (CubeDisk 0 × T))
    (CubeDisk.center 0, x)

def fromLabels : ModuleCat.of R (T →₀ R) ⟶ rootModule R T :=
  ModuleCat.ofHom (Finsupp.linearCombination R fun x ↦ pointClass R T x 1)

theorem fromLabels_single (x : T) (r : R) :
    fromLabels R T (Finsupp.single x r) = pointClass R T x r := by
  change (Finsupp.linearCombination R (fun x ↦ pointClass R T x 1)) _ = _
  rw [Finsupp.linearCombination_single]
  change r • pointClass R T x 1 = _
  rw [← map_smul]
  exact congrArg _ (mul_one r)

variable [DiscreteTopology T]

/-- Read off the coefficients on path components. -/
def toLabels : rootModule R T ⟶ ModuleCat.of R (T →₀ R) :=
  singularHomology₀Desc (X := TopCat.of (CubeDisk 0 × T)) (ModuleCat.of R R)
    (fun p ↦ ModuleCat.ofHom (Finsupp.lsingle p.2)) fun _ _ h ↦ by
      have e := (Joined.map (f := Prod.snd) ⟨h⟩ continuous_snd).eq_of_totallyDisconnectedSpace
      rw [e]

theorem pointClass_toLabels (x : T) :
    pointClass R T x ≫ toLabels R T = ModuleCat.ofHom (Finsupp.lsingle x) := by
  unfold pointClass toLabels
  rw [singularHomology₀Section_singularHomology₀Desc]

/-- A zero-dimensional disk over each discrete label gives a basis of H₀. -/
def rootIso : ModuleCat.of R (T →₀ R) ≅ rootModule R T where
  hom := fromLabels R T
  inv := toLabels R T
  hom_inv_id := by
    apply ModuleCat.hom_ext
    apply Finsupp.lhom_ext
    intro a r
    change (toLabels R T) ((fromLabels R T) (Finsupp.single a r)) = Finsupp.single a r
    rw [fromLabels_single, ← ModuleCat.comp_apply, pointClass_toLabels]
    rfl
  inv_hom_id := by
    apply singularHomology₀_hom_ext (ModuleCat.of R R)
    rintro ⟨z, a⟩
    rw [Subsingleton.elim z (CubeDisk.center 0), Category.comp_id]
    change pointClass R T a ≫ toLabels R T ≫ fromLabels R T = pointClass R T a
    rw [← Category.assoc, pointClass_toLabels]
    exact ModuleCat.hom_ext (LinearMap.ext fun r ↦ fromLabels_single R T a r)

/-- Homology of the disk family in the dimension of the disks. -/
abbrev group (n : ℕ) := (pair T n).singularHomology (ModuleCat.of R R) n

omit [DiscreteTopology T] in
/-- Successive suspensions give the change of dimension for disk families. -/
def stepIso (n : ℕ) : group R T n ≅ group R T (n + 1) :=
  asIso (RelativeSuspension.suspension (Y := TopCat.of (CubeDisk n × T))
    (boundary T n) (ModuleCat.of R R) n) ≪≫
    (TopPair.singularHomologyMapIso (ModuleCat.of R R) (peelIso T n) (n + 1)).symm

/-- The free module isomorphism oriented by repeated suspension. -/
def generators : (n : ℕ) → ModuleCat.of R (T →₀ R) ≅ group R T n
  | 0 =>
    letI : IsEmpty (pair T 0).snd := empty_boundary_zero T
    let e := asIso ((pair T 0).singularHomologyπ (ModuleCat.of R R) 0)
    rootIso R T ≪≫ e
  | n + 1 => generators n ≪≫ stepIso R T n

/-- The oriented generator at a label. -/
def gen (n : ℕ) (t : T) : group R T n :=
  (generators R T n).hom (Finsupp.single t 1)

theorem gen_zero (t : T) :
    gen R T 0 t = (pair T 0).singularHomologyπ (ModuleCat.of R R) 0 (pointClass R T t 1) := by
  change (pair T 0).singularHomologyπ (ModuleCat.of R R) 0 ((fromLabels R T) (Finsupp.single t 1)) = _
  rw [fromLabels_single]

theorem gen_succ (n : ℕ) (t : T) :
    gen R T (n + 1) t = (stepIso R T n).hom (gen R T n t) := rfl

variable {T} {U : Type} [TopologicalSpace U]

omit [DiscreteTopology T] in
theorem stepIso_natural (q : C(T, U)) (n : ℕ) :
    TopPair.singularHomologyMap (map q n) (ModuleCat.of R R) n ≫ (stepIso R U n).hom =
      (stepIso R T n).hom ≫ TopPair.singularHomologyMap (map q (n + 1))
        (ModuleCat.of R R) (n + 1) := by
  let A := TopPair.singularHomologyMapIso (ModuleCat.of R R) (peelIso U n) (n + 1)
  apply (cancel_mono A.hom).1
  unfold stepIso
  simp only [Iso.trans_hom, Iso.symm_hom, asIso_hom, Category.assoc]
  unfold A
  rw [Iso.inv_hom_id, Category.comp_id, TopPair.singularHomologyMapIso_hom,
    ← TopPair.singularHomologyMap_comp, map_peel, TopPair.singularHomologyMap_comp]
  erw [← TopPair.singularHomologyMapIso_hom (ModuleCat.of R R) (peelIso T n),
    Iso.inv_hom_id_assoc]
  exact RelativeSuspension.suspension_naturality _ _ _ _

variable [DiscreteTopology U]

/-- Changing labels sends each oriented generator to its namesake. -/
theorem map_gen (q : C(T, U)) (n : ℕ) (t : T) :
    TopPair.singularHomologyMap (map q n) (ModuleCat.of R R) n (gen R T n t) =
      gen R U n (q t) := by
  induction n with
  | zero =>
    rw [gen_zero, gen_zero]
    erw [← ModuleCat.comp_apply, ← TopPair.singularHomologyπ_naturality, ModuleCat.comp_apply]
    congr 1
    exact ConcreteCategory.congr_hom (singularHomology₀Section_naturality
      (ModuleCat.of R R) (onProduct q 0) (CubeDisk.center 0, t)) 1
  | succ n ih =>
    rw [gen_succ, gen_succ]
    erw [← ModuleCat.comp_apply, ← stepIso_natural, ModuleCat.comp_apply, ih]

end TopComb.DiskFamily
