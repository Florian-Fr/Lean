module

public import Mathlib.Algebra.Homology.Augment
public import TopComb.SpectralSequence.NerveCells

/-!
# Reduced cohomology of the cellular cochains

The augmented complex of the cellular cochains of a simplicial set `X` has one more term, the
functions on the empty simplex. Its cohomology is the reduced cohomology of `X`.

* `TopComb.augCellCochains`: the augmented complex, with the functions on the `n`-cells in degree
  `n + 1` and the coefficients in degree `0`.
* `TopComb.augCellCohomology`: the reduced cohomology `H̃^d(X; M)` for `d ∈ ℤ`, the cohomology of
  the augmented complex. It is `M` for `d = -1` if `X` is empty.
* `TopComb.augCellCohomologyEquivOfPos`: `H̃^d(X) ≅ H^d(X)` for `d ≥ 1`.
* `TopComb.finrank_cellCohomology_eq`: for `X ≠ ∅` with finitely many cells the ranks of `H^d(X)`
  and `H̃^d(X)` differ by `1` for `d = 0` and agree for `d ≠ 0`.
* `TopComb.homologyPiEquiv`: the homology of a complex that is a product in every degree.

## References

* D. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Sections 3.5 and 16.4.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits HomologicalComplex Module Opposite Simplicial SSet

universe u v w

namespace TopComb

/-! ### Homology of products -/

section Products

variable {R : Type*} [Ring R] {ι κ : Type*} {c : ComplexShape κ}
  {A : HomologicalComplex (ModuleCat.{v} R) c} {B : ι → HomologicalComplex (ModuleCat.{v} R) c}
  (p : ∀ i, A ⟶ B i)

/-- The class of a cycle vanishes exactly if the cycle is a boundary. -/
theorem kerHomologyClass_eq_zero_iff (A : HomologicalComplex (ModuleCat.{v} R) c) {i j k : κ}
    (hij : c.prev j = i) (hjk : c.next j = k) (z : LinearMap.ker (A.d j k).hom) :
    A.moduleCatKerHomologyClass hjk z = 0 ↔ ∃ y, A.d i j y = z.1 := by
  rw [A.moduleCatKerHomologyClass_eq_moduleCatHomologyClass]
  exact A.moduleCatHomologyClass_eq_zero_iff hjk _ _ hij z

/-- The homology vanishes if every cycle is a boundary. -/
theorem subsingleton_homology_of_exact (A : HomologicalComplex (ModuleCat.{v} R) c) {i j k : κ}
    (hij : c.prev j = i) (hjk : c.next j = k)
    (h : ∀ x : A.X j, A.d j k x = 0 → ∃ y, A.d i j y = x) :
    Subsingleton (A.homology j) := by
  refine subsingleton_of_forall_eq 0 fun ξ ↦ ?_
  obtain ⟨z, rfl⟩ := A.moduleCatKerHomologyClass_surjective hjk ξ
  exact (kerHomologyClass_eq_zero_iff A hij hjk z).2 (h z.1 z.2)

/-- If the chain maps `A → B i` identify every term of `A` with the product of the terms of the
`B i`, then they identify the homology of `A` with the product of the homology of the `B i`. -/
theorem bijective_pi_homologyMap (h : ∀ n, Function.Bijective fun (x : A.X n) i ↦ (p i).f n x)
    (n : κ) : Function.Bijective fun (x : A.homology n) i ↦ homologyMap (p i) n x := by
  have key (z : LinearMap.ker (A.d n (c.next n)).hom) (i : ι) :
      homologyMap (p i) n (A.moduleCatKerHomologyClass rfl z) =
        (B i).moduleCatKerHomologyClass rfl
          ⟨(p i).f n z, (p i).d_apply_eq_zero_of_d_apply_eq_zero n _ z z.2⟩ :=
    homologyMap_moduleCatKerHomologyClass rfl (p i) z
  constructor
  · have h₀ (x : A.homology n) (hx : ∀ i, homologyMap (p i) n x = 0) : x = 0 := by
      obtain ⟨z, rfl⟩ := A.moduleCatKerHomologyClass_surjective rfl x
      have hz (i : ι) : ∃ y, (B i).d (c.prev n) n y = (p i).f n z :=
        (kerHomologyClass_eq_zero_iff (B i) rfl rfl _).1 ((key z i).symm.trans (hx i))
      choose y hy using hz
      obtain ⟨w, hw⟩ := (h (c.prev n)).2 y
      refine (kerHomologyClass_eq_zero_iff A rfl rfl _).2 ⟨w, (h n).1 (funext fun i ↦ ?_)⟩
      refine Eq.trans ?_ (hy i)
      rw [← congrFun hw i]
      exact (ConcreteCategory.congr_hom ((p i).comm (c.prev n) n) w).symm
    intro x y hxy
    refine sub_eq_zero.1 (h₀ _ fun i ↦ ?_)
    rw [map_sub, sub_eq_zero]
    exact congrFun hxy i
  · intro y
    choose z hz using fun i ↦ (B i).moduleCatKerHomologyClass_surjective rfl (y i)
    obtain ⟨x, hx⟩ := (h n).2 fun i ↦ (z i).1
    have hx' : A.d n (c.next n) x = 0 := (h _).1 (funext fun i ↦ by
      refine (ConcreteCategory.congr_hom ((p i).comm n (c.next n)) x).symm.trans ?_
      refine Eq.trans ?_ (map_zero ((p i).f _).hom).symm
      refine (congrArg ((B i).d n (c.next n)) (congrFun hx i)).trans (z i).2)
    refine ⟨A.moduleCatKerHomologyClass rfl ⟨x, hx'⟩, funext fun i ↦ ?_⟩
    refine (key _ i).trans (Eq.trans ?_ (hz i))
    exact congrArg _ (Subtype.ext (congrFun hx i))

/-- The homology of a complex that is a product of complexes in every degree. -/
def homologyPiEquiv (h : ∀ n, Function.Bijective fun (x : A.X n) i ↦ (p i).f n x) (n : κ) :
    A.homology n ≃ₗ[R] ∀ i, (B i).homology n :=
  LinearEquiv.ofBijective (LinearMap.pi fun i ↦ (homologyMap (p i) n).hom)
    (bijective_pi_homologyMap p h n)

end Products

/-! ### The augmented complex -/

section Augmented

variable (R : Type*) [Ring R] (M : Type w) [AddCommGroup M] [Module R M] (X : SSet.{u})

/-- The constant functions on the vertices. The coefficients are written as functions on the empty
simplex. -/
def cellAugmentation : (PUnit.{u + 1} → M) →ₗ[R] cellFunctions R M X ⊥ 0 where
  toFun m := ⟨fun _ ↦ m PUnit.unit, fun σ hσ ↦ absurd hσ (by simp),
    fun σ hσ ↦ absurd hσ (Set.notMem_empty σ)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem cellAugmentation_apply (m : PUnit.{u + 1} → M) (σ : X _⦋0⦌) :
    (cellAugmentation R M X m).1 σ = m PUnit.unit := rfl

theorem cellAugmentation_comp_d :
    ModuleCat.ofHom (cellAugmentation R M X) ≫ (cellCochains R M X ⊥).d 0 1 = 0 := by
  refine ModuleCat.hom_ext (LinearMap.ext fun m ↦ Subtype.ext (funext fun σ ↦ ?_))
  refine (cellCochains_d_apply R 0 (cellAugmentation R M X m) σ).trans ?_
  rw [Fin.sum_univ_two, cellAugmentation_apply, cellAugmentation_apply]
  exact (by simp : (-1 : ℤ) ^ 0 • m PUnit.unit + (-1 : ℤ) ^ 1 • m PUnit.unit = 0)

/-- **The augmented cellular cochains**: the functions on the `n`-cells are in degree `n + 1`, and
the coefficients, as functions on the empty simplex, are in degree `0`. -/
def augCellCochains : CochainComplex (ModuleCat.{max u w} R) ℕ :=
  (cellCochains R M X ⊥).augment (X := ModuleCat.of R (PUnit.{u + 1} → M))
    (ModuleCat.ofHom (cellAugmentation R M X)) (cellAugmentation_comp_d R M X)

/-- **The reduced cohomology** `H̃^d(X; M)`, `d ∈ ℤ`, of the cellular cochains of a simplicial set:
the cohomology of the augmented complex in degree `d + 1`. -/
abbrev augCellCohomology (d : ℤ) : ModuleCat.{max u w} R :=
  ((augCellCochains R M X).extend ComplexShape.embeddingUpNat).homology (d + 1)

/-- For `d + 1 = n ≥ 0`, the reduced cohomology `H̃^d(X; M)` is the cohomology of the augmented
complex in degree `n`. -/
def augCellCohomologyNatEquiv {d : ℤ} {n : ℕ} (h : d + 1 = n) :
    augCellCohomology R M X d ≃ₗ[R] (augCellCochains R M X).homology n :=
  homologyExtendEquiv ComplexShape.embeddingUpNat (augCellCochains R M X) h.symm

/-- The reduced cohomology in equal degrees. -/
def augCellCohomologyCongr {d d' : ℤ} (h : d = d') :
    augCellCohomology R M X d ≃ₗ[R] augCellCohomology R M X d' := by
  subst h
  exact LinearEquiv.refl R _

theorem subsingleton_augCellCohomology_of_lt {d : ℤ} (hd : d < -1) :
    Subsingleton (augCellCohomology R M X d) :=
  subsingleton_extend_homology ComplexShape.embeddingUpNat (augCellCochains R M X) fun i hi ↦ by
    change (i : ℤ) = d + 1 at hi
    lia

/-- In positive degrees the reduced cohomology is the cohomology. -/
def augHomologySuccEquiv (n : ℕ) :
    (augCellCochains R M X).homology (n + 2) ≃ₗ[R] (cellCochains R M X ⊥).homology (n + 1) :=
  (ShortComplex.homologyMapIso ((augCellCochains R M X).isoSc' (n + 1) (n + 2) (n + 3)
      (CochainComplex.prev_nat_succ _) (CochainComplex.next _ _)) ≪≫
    (ShortComplex.homologyMapIso ((cellCochains R M X ⊥).isoSc' n (n + 1) (n + 2)
      (CochainComplex.prev_nat_succ _) (CochainComplex.next _ _))).symm).toLinearEquiv

/-- In degrees `d ≥ 1` the reduced cohomology is the cohomology. -/
def augCellCohomologyEquivOfPos {d : ℤ} {n : ℕ} (h : d = n + 1) :
    augCellCohomology R M X d ≃ₗ[R] (cellCochains R M X ⊥).homology (n + 1) :=
  augCellCohomologyNatEquiv R M X (n := n + 2) (by rw [h]; push_cast; ring) ≪≫ₗ
    augHomologySuccEquiv R M X n

end Augmented

/-! ### Maps -/

section Maps

variable (R : Type*) [Ring R] (M : Type w) [AddCommGroup M] [Module R M] {X Y Z : SSet.{u}}

/-- The components of the map of augmented complexes induced by a map of simplicial sets. -/
def augCellCochainsMapF (f : X ⟶ Y) (n : ℕ) :
    (augCellCochains R M Y).X n ⟶ (augCellCochains R M X).X n :=
  match n with
  | 0 => 𝟙 _
  | n + 1 => (cellCochainsMap R M f (B := ⊥) bot_le).f n

/-- The map of the augmented cellular cochains induced by a map of simplicial sets. -/
def augCellCochainsMap (f : X ⟶ Y) : augCellCochains R M Y ⟶ augCellCochains R M X where
  f := augCellCochainsMapF R M f
  comm' := by
    rintro n _ rfl
    cases n with
    | zero => rfl
    | succ n => exact (cellCochainsMap R M f (B := ⊥) bot_le).comm n (n + 1)

/-- Isomorphic simplicial sets have isomorphic augmented cellular cochains. -/
def augCellCochainsIso (e : X ≅ Y) : augCellCochains R M Y ≅ augCellCochains R M X :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦
      { hom := augCellCochainsMapF R M e.hom n
        inv := augCellCochainsMapF R M e.inv n
        hom_inv_id := by
          cases n with
          | zero => rfl
          | succ n =>
            refine ModuleCat.hom_ext (LinearMap.ext fun φ ↦ Subtype.ext (funext fun σ ↦ ?_))
            exact congrArg (φ : cellFunctions R M Y ⊥ n).1
              (ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id (op ⦋n⦌)) σ)
        inv_hom_id := by
          cases n with
          | zero => rfl
          | succ n =>
            refine ModuleCat.hom_ext (LinearMap.ext fun φ ↦ Subtype.ext (funext fun σ ↦ ?_))
            exact congrArg (φ : cellFunctions R M X ⊥ n).1
              (ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id (op ⦋n⦌)) σ) })
    fun n m _ ↦ (augCellCochainsMap R M e.hom).comm n m

/-- Isomorphic simplicial sets have isomorphic relative cellular cochains. -/
def cellCochainsIsoOfIso (e : X ≅ Y) {A : X.Subcomplex} {B : Y.Subcomplex}
    (h : A = B.preimage e.hom) : cellCochains R M Y B ≅ cellCochains R M X A where
  hom := cellCochainsMap R M e.hom h.le
  inv := cellCochainsMap R M e.inv fun n σ hσ ↦ by
    rw [h]
    have he : e.hom.app n (e.inv.app n σ) = σ :=
      ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id n) σ
    change e.hom.app n (e.inv.app n σ) ∈ B.obj n
    rwa [he]
  hom_inv_id := by
    ext n φ
    refine Subtype.ext (funext fun σ ↦ ?_)
    exact congrArg (φ : cellFunctions R M Y B n).1
      (ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id (op ⦋n⦌)) σ)
  inv_hom_id := by
    ext n φ
    refine Subtype.ext (funext fun σ ↦ ?_)
    exact congrArg (φ : cellFunctions R M X A n).1
      (ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id (op ⦋n⦌)) σ)

/-- Isomorphic simplicial sets have the same reduced cohomology. -/
def augCellCohomologyEquivOfIso (e : X ≅ Y) (d : ℤ) :
    augCellCohomology R M Y d ≃ₗ[R] augCellCohomology R M X d :=
  (homologyMapIso ((ComplexShape.embeddingUpNat.extendFunctor _).mapIso
    (augCellCochainsIso R M e)) (d + 1)).toLinearEquiv

end Maps

/-! ### Ranks -/

section Empty

variable (R : Type*) [Ring R] (M : Type w) [AddCommGroup M] [Module R M] (X : SSet.{u})
  [IsEmpty (X _⦋0⦌)]

include X in
theorem isEmpty_simplices_of_isEmpty (n : ℕ) : IsEmpty (X _⦋n⦌) :=
  ⟨fun σ ↦ isEmptyElim (X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op σ)⟩

/-- The reduced cohomology of the empty simplicial set is `M` in degree `-1`. -/
def augCellCohomologyNegOneEquiv : augCellCohomology R M X (-1) ≃ₗ[R] M :=
  augCellCohomologyNatEquiv R M X (n := 0) (by simp) ≪≫ₗ
    (LinearEquiv.ofBijective ((augCellCochains R M X).moduleCatKerHomologyClass
      (CochainComplex.next ℕ 0)) ⟨by
        refine (injective_iff_map_eq_zero _).2 fun z hz ↦ ?_
        obtain ⟨y, hy⟩ := (kerHomologyClass_eq_zero_iff _ CochainComplex.prev_nat_zero
          (CochainComplex.next ℕ 0) z).1 hz
        rw [(augCellCochains R M X).shape _ _ (by simp)] at hy
        exact Subtype.ext hy.symm,
      (augCellCochains R M X).moduleCatKerHomologyClass_surjective _⟩).symm ≪≫ₗ
    LinearEquiv.ofTop _ (eq_top_iff.2 fun m _ ↦ by
      have := isEmpty_simplices_of_isEmpty X 0
      exact Subtype.ext (funext fun σ ↦ isEmptyElim σ)) ≪≫ₗ
    LinearEquiv.funUnique PUnit.{u + 1} R M

/-- The reduced cohomology of the empty simplicial set vanishes in degrees `d ≠ -1`. -/
theorem subsingleton_augCellCohomology_of_isEmpty {d : ℤ} (hd : d ≠ -1) :
    Subsingleton (augCellCohomology R M X d) := by
  rcases lt_or_gt_of_ne hd with h | h
  · exact subsingleton_augCellCohomology_of_lt R M X h
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ d by lia)
    have : Subsingleton ((augCellCochains R M X).X (n + 1)) := ⟨fun φ ψ ↦
      have := isEmpty_simplices_of_isEmpty X n
      Subtype.ext (funext fun σ ↦ isEmptyElim σ)⟩
    have := SpectralSequence.subsingleton_homology (augCellCochains R M X) (n + 1)
    exact (augCellCohomologyNatEquiv R M X (n := n + 1) (by lia)).injective.subsingleton

end Empty

section Ranks

variable (R : Type w) [Ring R] [Nontrivial R] [IsNoetherianRing R] [HasRankNullity.{max u w} R]
  (X : SSet.{u}) [X.Finite]

omit [Nontrivial R] [HasRankNullity.{max u w} R] in
theorem finite_augCellCohomology (d : ℤ) :
    Module.Finite R (augCellCohomology R R X d) := by
  by_cases hd : d < -1
  · have := subsingleton_augCellCohomology_of_lt R R X hd
    infer_instance
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ d + 1 by lia)
  have : Module.Finite R ((augCellCochains R R X).X n) := by
    cases n with
    | zero => exact inferInstanceAs (Module.Finite R (PUnit.{u + 1} → R))
    | succ n => exact finite_cellCochains_X R R (⊥ : X.Subcomplex) n
  exact Module.Finite.equiv (augCellCohomologyNatEquiv R R X hn).symm

/-- **The ranks of cohomology and reduced cohomology.** If `X` has a vertex, then
`rk H^d(X) = rk H̃^d(X)` for `d ≠ 0`, and `rk H⁰(X) = rk H̃⁰(X) + 1`. -/
theorem finrank_cellCohomology_eq [Nonempty (X _⦋0⦌)] (d : ℤ) :
    finrank R (cellCohomology R X d) =
      finrank R (augCellCohomology R R X d) + if d = 0 then 1 else 0 := by
  have hinj : Function.Injective (cellAugmentation R R X) := fun m m' h ↦ by
    obtain ⟨σ⟩ := ‹Nonempty (X _⦋0⦌)›
    exact funext fun _ ↦ congrFun (congrArg Subtype.val h) σ
  have hX₀ : Module.Finite R ((augCellCochains R R X).X 0) :=
    inferInstanceAs (Module.Finite R (PUnit.{u + 1} → R))
  have hX₁ : Module.Finite R ((augCellCochains R R X).X 1) :=
    finite_cellCochains_X R R (⊥ : X.Subcomplex) 0
  have hrk₀ : finrank R ((augCellCochains R R X).X 0) = 1 :=
    (LinearEquiv.funUnique PUnit.{u + 1} R R).finrank_eq.trans (finrank_self R)
  have hε : finrank R (LinearMap.range ((augCellCochains R R X).d 0 1).hom) = 1 :=
    ((LinearEquiv.ofInjective _ hinj).finrank_eq.symm).trans hrk₀
  rcases lt_trichotomy d 0 with hd | rfl | hd
  · rw [ite_eq_right hd.ne, add_zero]
    have := subsingleton_cellCohomology_of_neg R X hd
    rw [finrank_zero_of_subsingleton]
    by_cases hd' : d < -1
    · have := subsingleton_augCellCohomology_of_lt R R X hd'
      rw [finrank_zero_of_subsingleton]
    · rw [(augCellCohomologyNatEquiv R R X (n := 0) (by lia)).finrank_eq]
      have h := SpectralSequence.finrank_X_eq (augCellCochains R R X)
        CochainComplex.prev_nat_zero (CochainComplex.next ℕ 0)
      rw [zero_add, hrk₀, hε] at h
      lia
  · change finrank R (cellCohomology R X ((0 : ℕ) : ℤ)) = _
    rw [ite_eq_left rfl, (augCellCohomologyNatEquiv R R X (n := 1) (by simp)).finrank_eq,
      (cellCohomologyNatEquiv R X 0).finrank_eq]
    have h := SpectralSequence.finrank_X_eq (augCellCochains R R X)
      (CochainComplex.prev_nat_succ 0) (CochainComplex.next ℕ 1)
    have : Module.Finite R ((cellCochains R R X ⊥).X 0) := hX₁
    have h' := SpectralSequence.finrank_X_eq (cellCochains R R X ⊥)
      CochainComplex.prev_nat_zero (CochainComplex.next ℕ 0)
    have h₀ : finrank R (LinearMap.range ((cellCochains R R X ⊥).d 0 0).hom) = 0 := by
      rw [(cellCochains R R X ⊥).shape 0 0 (by simp)]
      exact (congrArg (fun N : Submodule R _ ↦ finrank R N) LinearMap.range_zero).trans
        (finrank_bot R _)
    rw [hε] at h
    rw [h₀] at h'
    have e : finrank R ((augCellCochains R R X).X 1) = finrank R ((cellCochains R R X ⊥).X 0) := rfl
    have e' : finrank R (LinearMap.range ((augCellCochains R R X).d 1 2).hom) =
      finrank R (LinearMap.range ((cellCochains R R X ⊥).d 0 1).hom) := rfl
    lia
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, d = n + 1 := ⟨(d - 1).toNat, by lia⟩
    rw [ite_eq_right hd.ne', add_zero, (augCellCohomologyEquivOfPos R R X rfl).finrank_eq]
    exact (cellCohomologyNatEquiv R X (n + 1)).finrank_eq

end Ranks

end TopComb
