module

public import TopComb.GCW.SuspensionIso
public import TauCeti.AlgebraicTopology.Singular.Empty

/-!
# Families of disks and connected fibres

A surjection of labels onto a discrete space, with path-connected fibres, induces
an isomorphism in degree n on the corresponding products with the n-disk relative
to the sphere. The proof starts with the classes of points in zeroth homology.
The induction step uses the natural relative suspension isomorphism.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti AlgebraicTopology Topology Set unitInterval

namespace TopComb.DiskFamily

variable {T U : Type} [TopologicalSpace T] [TopologicalSpace U]

/-- Boundary in a product of a disk with a space of labels. -/
def boundary (T : Type) (n : ℕ) : Set (CubeDisk n × T) :=
  {p | ‖(p.1 : Fin n → ℝ)‖ = 1}

/-- The disk pair parametrized by T. -/
abbrev pair (T : Type) [TopologicalSpace T] (n : ℕ) : TopPair :=
  TopPair.ofSubset (X := TopCat.of (CubeDisk n × T)) (boundary T n)

/-- The ambient map on disk families induced by a map of labels. -/
def onProduct (q : C(T, U)) (n : ℕ) : TopCat.of (CubeDisk n × T) ⟶ TopCat.of (CubeDisk n × U) :=
  TopCat.ofHom ⟨fun p ↦ (p.1, q p.2), by fun_prop⟩

theorem onProduct_boundary (q : C(T, U)) (n : ℕ) :
    MapsTo (onProduct q n) (boundary T n) (boundary U n) := fun _ h ↦ h

/-- Change of labels as a map of pairs. -/
def map (q : C(T, U)) (n : ℕ) : pair T n ⟶ pair U n :=
  RelativeSuspension.subsetMap (onProduct q n) (onProduct_boundary q n)

variable (T) in
/-- Peel off the first coordinate of the cube. -/
def peel (n : ℕ) : CubeDisk (n + 1) × T ≃ₜ I × CubeDisk n × T :=
  ((cubeSuccHomeomorph n).prodCongr (Homeomorph.refl T)).trans
    (Homeomorph.prodAssoc _ _ _)

theorem peel_mem {n : ℕ} (p : CubeDisk (n + 1) × T) :
    peel T n p ∈ RelativeSuspension.base
      (Y := TopCat.of (CubeDisk n × T)) (boundary T n) ↔ p ∈ boundary T (n + 1) :=
  cubeSuccHomeomorph_mem_iff p.1

variable (T) in
/-- A family of successor-dimensional disks is the suspension of the previous family. -/
def peelIso (n : ℕ) : pair T (n + 1) ≅
    RelativeSuspension.pair (Y := TopCat.of (CubeDisk n × T)) (boundary T n) where
  hom := RelativeSuspension.subsetMap (TopCat.ofHom ⟨peel T n, (peel T n).continuous⟩)
    fun p hp ↦ (peel_mem p).2 hp
  inv := RelativeSuspension.subsetMap (TopCat.ofHom ⟨(peel T n).symm, (peel T n).symm.continuous⟩)
    fun p hp ↦ (peel_mem ((peel T n).symm p)).1 (by rwa [Homeomorph.apply_symm_apply])
  hom_inv_id := by
    apply TopPair.hom_ext_of_fst
    apply TopCat.ext
    intro p
    exact (peel T n).symm_apply_apply p
  inv_hom_id := by
    apply TopPair.hom_ext_of_fst
    apply TopCat.ext
    intro p
    exact (peel T n).apply_symm_apply p

theorem map_peel (q : C(T, U)) (n : ℕ) :
    map q (n + 1) ≫ (peelIso U n).hom = (peelIso T n).hom ≫
      RelativeSuspension.pairMap (onProduct q n) (onProduct_boundary q n) :=
  TopPair.hom_ext_of_fst _ rfl

variable {A : Type 1} [Category.{0} A] [HasCoproducts.{0} A] [Abelian A] (R : A)

/-- Maps taking every point to the same path component agree on zeroth homology. -/
theorem map_zero_eq {P Q : TopCat.{0}} (f g : P ⟶ Q) (h : ∀ x, Joined (f x) (g x)) :
    ((singularHomologyFunctor A 0).obj R).map f =
      ((singularHomologyFunctor A 0).obj R).map g := by
  apply singularHomology₀_hom_ext R
  intro x
  rw [singularHomology₀Section_naturality, singularHomology₀Section_naturality]
  exact singularHomology₀Section_eq_of_joined R (h x)

variable [DiscreteTopology U] (q : C(T, U)) (hq : Function.Surjective q)
  (hj : ∀ x y, q x = q y → Joined x y)

include hq hj in
theorem onProduct_zero_isIso :
    IsIso (((singularHomologyFunctor A 0).obj R).map (onProduct q 0)) := by
  let F := (singularHomologyFunctor A 0).obj R
  let s : C(U, T) := ⟨Function.surjInv hq, continuous_of_discreteTopology⟩
  have hs : ∀ u, q (s u) = u := Function.surjInv_eq hq
  refine ⟨F.map (onProduct s 0), ?_, ?_⟩
  · rw [← F.map_comp, ← F.map_id]
    exact map_zero_eq R _ _ fun x ↦
      (Joined.refl x.1).prod (hj (s (q x.2)) x.2 (hs _))
  · rw [← F.map_comp, ← F.map_id]
    exact map_zero_eq R _ _ fun x ↦
      (Joined.refl x.1).prod (hj' (s := s) (q := q) hs x.2)
where
  hj' {s : C(U,T)} {q : C(T,U)} (hs : ∀ u, q (s u) = u) (u : U) : Joined (q (s u)) u := by
    rw [hs]

variable (T) in
theorem empty_boundary_zero : IsEmpty (pair T 0).snd := by
  refine ⟨fun p ↦ ?_⟩
  have h : ‖(p.val.1 : Fin 0 → ℝ)‖ = 1 := p.property
  rw [CubeDisk.norm_eq_zero] at h
  exact zero_ne_one h

include hq hj in
theorem map_zero_isIso : IsIso (TopPair.singularHomologyMap (map q 0) R 0) := by
  have := empty_boundary_zero T
  have := empty_boundary_zero U
  have h : IsIso (SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.fst (map q 0))) R 0) :=
    onProduct_zero_isIso R q hq hj
  apply (isIso_comp_left_iff ((pair T 0).singularHomologyπ R 0) _).1
  rw [← TopPair.singularHomologyπ_naturality]
  exact IsIso.comp_isIso' h (inferInstanceAs (IsIso ((pair U 0).singularHomologyπ R 0)))

include hq hj in
/-- Connected fibres and discrete target suffice in the dimension of the disks. -/
theorem map_isIso (n : ℕ) : IsIso (TopPair.singularHomologyMap (map q n) R n) := by
  induction n with
  | zero => exact map_zero_isIso R q hq hj
  | succ n ih =>
    have hn := RelativeSuspension.suspension_naturality R (onProduct q n)
      (onProduct_boundary q n) n
    have hi : IsIso (TopPair.singularHomologyMap
        (RelativeSuspension.pairMap (onProduct q n) (onProduct_boundary q n)) R (n + 1)) := by
      apply (isIso_comp_left_iff (RelativeSuspension.suspension
        (Y := TopCat.of (CubeDisk n × T)) (boundary T n) R n) _).1
      rw [← hn]
      exact IsIso.comp_isIso' ih (RelativeSuspension.isIso_suspension _ _ _)
    apply (isIso_comp_right_iff _ (TopPair.singularHomologyMapIso R (peelIso U n) (n + 1)).hom).1
    rw [TopPair.singularHomologyMapIso_hom, ← TopPair.singularHomologyMap_comp, map_peel,
      TopPair.singularHomologyMap_comp, ← TopPair.singularHomologyMapIso_hom]
    infer_instance

end TopComb.DiskFamily
