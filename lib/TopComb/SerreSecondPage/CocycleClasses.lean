module

public import TauCeti.Algebra.Homology.ModuleCat.Basic
public import Mathlib.Algebra.Homology.ConcreteCategory

/-!
# Classes of cocycles

For a cochain complex `K` of modules in non-negative degrees, `TopComb.kerClass z hz` is the
cohomology class of an element `z` with `d z = 0`. Additive maps of complexes of modules over
different rings that commute with the differentials induce additive maps in cohomology
(`TopComb.homologyAddMap`).
-/

@[expose] public section

noncomputable section

open CategoryTheory HomologicalComplex

universe v v'

namespace TopComb

section Class

variable {R : Type*} [Ring R] {K L : CochainComplex (ModuleCat.{v} R) ℕ} {n : ℕ}

/-- The cohomology class of an element with vanishing coboundary. -/
def kerClass (z : K.X n) (hz : K.d n (n + 1) z = 0) : K.homology n :=
  K.homologyπ n (K.moduleCatCyclesMk z (n + 1) (CochainComplex.next ℕ n) hz)

theorem moduleCatKerHomologyClass_eq (z : LinearMap.ker (K.d n (n + 1)).hom) :
    K.moduleCatKerHomologyClass (CochainComplex.next ℕ n) z = kerClass z.1 z.2 := by
  rw [moduleCatKerHomologyClass_eq_moduleCatHomologyClass]
  exact K.moduleCatHomologyClass_apply (CochainComplex.next ℕ n) _ _ z

theorem exists_kerClass (c : K.homology n) : ∃ z hz, kerClass (K := K) z hz = c := by
  obtain ⟨z, rfl⟩ := K.moduleCatKerHomologyClass_surjective (CochainComplex.next ℕ n) c
  exact ⟨z.1, z.2, (moduleCatKerHomologyClass_eq z).symm⟩

theorem kerClass_congr {z z' : K.X n} (h : z = z') (hz : K.d n (n + 1) z = 0) :
    kerClass z hz = kerClass z' (h ▸ hz) := by
  subst h
  rfl

theorem kerClass_eq_iff {z z' : K.X n} (hz : K.d n (n + 1) z = 0) (hz' : K.d n (n + 1) z' = 0) :
    kerClass z hz = kerClass z' hz' ↔ ∃ w : K.X (n - 1), K.d (n - 1) n w = z - z' := by
  have hp : (ComplexShape.up ℕ).prev n = n - 1 := by
    cases n with
    | zero => exact CochainComplex.prev_nat_zero
    | succ n => exact CochainComplex.prev_nat_succ n
  rw [kerClass, kerClass, K.moduleCat_homologyπ_eq_iff hp, iCycles_moduleCatCyclesMk,
    iCycles_moduleCatCyclesMk]

theorem kerClass_add {z z' : K.X n} (hz : K.d n (n + 1) z = 0) (hz' : K.d n (n + 1) z' = 0)
    (h : K.d n (n + 1) (z + z') = 0) :
    kerClass (z + z') h = kerClass z hz + kerClass z' hz' := by
  have h₁ := map_add (K.moduleCatKerHomologyClass (CochainComplex.next ℕ n)) ⟨z, hz⟩ ⟨z', hz'⟩
  rwa [moduleCatKerHomologyClass_eq, moduleCatKerHomologyClass_eq,
    moduleCatKerHomologyClass_eq] at h₁

theorem kerClass_smul (r : R) {z : K.X n} (hz : K.d n (n + 1) z = 0)
    (h : K.d n (n + 1) (r • z) = 0) : kerClass (r • z) h = r • kerClass z hz := by
  have h₁ := map_smul (K.moduleCatKerHomologyClass (CochainComplex.next ℕ n)) r ⟨z, hz⟩
  rwa [moduleCatKerHomologyClass_eq, moduleCatKerHomologyClass_eq] at h₁

theorem kerClass_zero (h : K.d n (n + 1) 0 = 0) : kerClass (K := K) (n := n) 0 h = 0 := by
  have h₁ := map_zero (K.moduleCatKerHomologyClass (CochainComplex.next ℕ n))
  rwa [moduleCatKerHomologyClass_eq] at h₁

theorem kerClass_eq_zero_iff (z : K.X n) (hz : K.d n (n + 1) z = 0) :
    kerClass z hz = 0 ↔ ∃ w : K.X (n - 1), K.d (n - 1) n w = z := by
  rw [← kerClass_zero (map_zero _), kerClass_eq_iff]
  simp only [sub_zero]

theorem d_f_eq_zero (f : K ⟶ L) {z : K.X n} (hz : K.d n (n + 1) z = 0) :
    L.d n (n + 1) (f.f n z) = 0 :=
  f.d_apply_eq_zero_of_d_apply_eq_zero n (n + 1) z hz

theorem homologyMap_kerClass (f : K ⟶ L) (z : K.X n) (hz : K.d n (n + 1) z = 0) :
    homologyMap f n (kerClass z hz) = kerClass (f.f n z) (d_f_eq_zero f hz) := by
  have h := homologyMap_moduleCatKerHomologyClass (CochainComplex.next ℕ n) f ⟨z, hz⟩
  rwa [moduleCatKerHomologyClass_eq, moduleCatKerHomologyClass_eq] at h

/-- **The connecting homomorphism on cocycles.** -/
theorem δ_kerClass {S : ShortComplex (CochainComplex (ModuleCat.{v} R) ℕ)} (hS : S.ShortExact)
    (z : S.X₃.X n) (hz : S.X₃.d n (n + 1) z = 0) (y : S.X₂.X n) (hy : S.g.f n y = z)
    (x : S.X₁.X (n + 1)) (hx : S.f.f (n + 1) x = S.X₂.d n (n + 1) y)
    (hdx : S.X₁.d (n + 1) (n + 1 + 1) x = 0) :
    hS.δ n (n + 1) rfl (kerClass z hz) = kerClass x hdx := by
  refine hS.moduleCat_δ_homologyπ n (n + 1) rfl _ y ?_ _ ?_
  · exact hy.trans (S.X₃.iCycles_moduleCatCyclesMk _ z _ (CochainComplex.next ℕ n) hz).symm
  · exact (congrArg _ (S.X₁.iCycles_moduleCatCyclesMk _ x _
      (CochainComplex.next ℕ (n + 1)) hdx)).trans hx

end Class

section Additive

variable {R : Type*} [Ring R] {R' : Type*} [Ring R'] {K : CochainComplex (ModuleCat.{v} R) ℕ}
  {L : CochainComplex (ModuleCat.{v'} R') ℕ} (f : ∀ n, K.X n →+ L.X n)
  (hf : ∀ n m x, f m (K.d n m x) = L.d n m (f n x))

include hf in
theorem d_addMap_eq_zero {n : ℕ} {z : K.X n} (hz : K.d n (n + 1) z = 0) :
    L.d n (n + 1) (f n z) = 0 := by
  rw [← hf, hz, map_zero]

theorem exists_homologyAddMap (n : ℕ) : ∃ φ : K.homology n →+ L.homology n,
    ∀ z hz, φ (kerClass z hz) = kerClass (f n z) (d_addMap_eq_zero f hf hz) := by
  let ψ : LinearMap.ker (K.d n (n + 1)).hom →+ L.homology n :=
    { toFun := fun z ↦ kerClass (f n z.1) (d_addMap_eq_zero f hf z.2)
      map_zero' := (kerClass_congr (map_zero (f n)) _).trans (kerClass_zero _)
      map_add' := fun z z' ↦ (kerClass_congr (map_add (f n) z.1 z'.1) _).trans
        (kerClass_add _ _ _) }
  let π := (K.moduleCatKerHomologyClass (CochainComplex.next ℕ n)).toAddMonoidHom
  have hπ : Function.Surjective π :=
    K.moduleCatKerHomologyClass_surjective (CochainComplex.next ℕ n)
  have hk : π.ker ≤ ψ.ker := by
    rintro z hz
    have hz : kerClass z.1 z.2 = 0 := (moduleCatKerHomologyClass_eq z).symm.trans hz
    obtain ⟨w, hw⟩ := (kerClass_eq_zero_iff z.1 z.2).1 hz
    exact (kerClass_eq_zero_iff _ _).2 ⟨f (n - 1) w, by rw [← hf, hw]⟩
  exact ⟨AddMonoidHom.liftOfRightInverse π _ (Function.rightInverse_surjInv hπ) ⟨ψ, hk⟩,
    fun z hz ↦ (congrArg _ (moduleCatKerHomologyClass_eq ⟨z, hz⟩).symm).trans <|
      AddMonoidHom.liftOfRightInverse_comp_apply π _ (Function.rightInverse_surjInv hπ)
      ⟨ψ, hk⟩ ⟨z, hz⟩⟩

/-- **The homomorphism in cohomology** induced by additive maps that commute with the
differentials. -/
def homologyAddMap (n : ℕ) : K.homology n →+ L.homology n :=
  (exists_homologyAddMap f hf n).choose

theorem homologyAddMap_kerClass {n : ℕ} (z : K.X n) (hz : K.d n (n + 1) z = 0) :
    homologyAddMap f hf n (kerClass z hz) = kerClass (f n z) (d_addMap_eq_zero f hf hz) :=
  (exists_homologyAddMap f hf n).choose_spec z hz

theorem bijective_homologyAddMap (h : ∀ n, Function.Bijective (f n)) (n : ℕ) :
    Function.Bijective (homologyAddMap f hf n) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun c hc ↦ ?_, fun c ↦ ?_⟩
  · obtain ⟨z, hz, rfl⟩ := exists_kerClass c
    rw [homologyAddMap_kerClass, kerClass_eq_zero_iff] at hc
    obtain ⟨w, hw⟩ := hc
    obtain ⟨w, rfl⟩ := (h _).2 w
    exact (kerClass_eq_zero_iff _ _).2 ⟨w, (h n).1 (by rw [hf, hw])⟩
  · obtain ⟨z, hz, rfl⟩ := exists_kerClass c
    obtain ⟨z, rfl⟩ := (h n).2 z
    exact ⟨kerClass z ((h _).1 (by rw [hf, hz, map_zero])), homologyAddMap_kerClass f hf z _⟩

end Additive

end TopComb
