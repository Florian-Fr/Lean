module

public import TopComb.KTheory.Clutching.Product

@[expose] public section

/-!
# Unitary matrices in the standard Bott clutching

The standard clutching path associated to a unitary clutching function consists of unitary
matrices. Consequently its clutched idempotents are orthogonal projections. These identities
identify the coordinate clutching with the relative Thom class; see Atiyah–Bott,
*On the periodicity theorem for complex vector bundles* (1964), §2.
-/

noncomputable section

namespace TopComb.KTheory

open Matrix

variable {α : Type} [Fintype α] [DecidableEq α]

theorem rotMat_conjTranspose (θ : ℝ) : (rotMat α θ)ᴴ = rotMat α (-θ) := by
  simp [rotMat, fromBlocks_conjTranspose, conjTranspose_smul, neg_smul]

theorem rotMat_unitary (θ : ℝ) : (rotMat α θ)ᴴ * rotMat α θ = 1 := by
  rw [rotMat_conjTranspose, rotMat_neg_mul_rotMat]

theorem rotPath_unitary {A : Matrix α α ℂ} (hA : Aᴴ * A = 1) (θ : ℝ) :
    (rotPath A A⁻¹ θ)ᴴ * rotPath A A⁻¹ θ = 1 := by
  have hA' : A * Aᴴ = 1 := mul_eq_one_comm.mp hA
  have hD : (fromBlocks A 0 0 (1 : Matrix α α ℂ))ᴴ * fromBlocks A 0 0 1 = 1 := by
    simp [fromBlocks_conjTranspose, fromBlocks_multiply, hA]
  have hDi : (fromBlocks A⁻¹ 0 0 (1 : Matrix α α ℂ))ᴴ * fromBlocks A⁻¹ 0 0 1 = 1 := by
    rw [Matrix.inv_eq_left_inv hA]
    simp [fromBlocks_conjTranspose, fromBlocks_multiply, hA']
  have hu {B : Matrix (α ⊕ α) (α ⊕ α) ℂ} (hB : Bᴴ * B = 1) : B ∈ unitaryGroup (α ⊕ α) ℂ :=
    mem_unitaryGroup_iff'.mpr hB
  exact mem_unitaryGroup_iff'.mp <| mul_mem (mul_mem (mul_mem (hu hD) (hu (rotMat_unitary θ)))
    (hu hDi)) (hu (rotMat_unitary (-θ)))

variable {X : Type} [TopologicalSpace X]

theorem clutch_path_unitary (G : C(X × Circle, Matrix α α ℂ))
    (hG : ∀ p, (G p).det ≠ 0) (hU : ∀ p, (G p)ᴴ * G p = 1)
    (p : X × unitInterval × Circle) :
    ((clutch G hG).path p)ᴴ * (clutch G hG).path p = 1 :=
  rotPath_unitary (hU _) _

theorem bottFun_unitary (X : Type) [TopologicalSpace X] (p : X × Circle) :
    (bottFun X p)ᴴ * bottFun X p = 1 := by
  have hz : (p.2 : ℂ) * star (p.2 : ℂ) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Circle.normSq_coe]
    simp
  simp only [bottFun, ContinuousMap.coe_mk, conjTranspose_smul, conjTranspose_one,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
  rw [hz, one_smul]

theorem bottClutch_path_unitary (X : Type) [TopologicalSpace X]
    (p : X × unitInterval × Circle) :
    ((bottClutch X).path p)ᴴ * (bottClutch X).path p = 1 :=
  clutch_path_unitary _ _ (bottFun_unitary X) p

theorem trivBase_conjTranspose (X : Type) [TopologicalSpace X] (x : X) :
    (trivBase X α x)ᴴ = trivBase X α x := by
  simp [trivBase, IdemFamily.blockDiag_apply, fromBlocks_conjTranspose]

variable [CompactSpace X] [T2Space X]

theorem bottClutch_idem_conjTranspose (q : X × Sphere2) :
    ((bottClutch X).idem q)ᴴ = (bottClutch X).idem q := by
  obtain ⟨p, rfl⟩ := suspMap_surjective q
  rw [ClutchPath.idem_suspMap, ClutchPath.cyl_apply,
    Matrix.inv_eq_left_inv (bottClutch_path_unitary X p), conjTranspose_mul,
    conjTranspose_mul, conjTranspose_conjTranspose]
  change (bottClutch X).path p * ((trivBase X Unit p.1)ᴴ * ((bottClutch X).path p)ᴴ) =
    (bottClutch X).path p * trivBase X Unit p.1 * ((bottClutch X).path p)ᴴ
  rw [trivBase_conjTranspose]
  exact (Matrix.mul_assoc _ _ _).symm

end TopComb.KTheory
