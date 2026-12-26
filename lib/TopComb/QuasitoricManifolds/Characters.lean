module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Data.ZMod.IntUnitsPower
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import TopComb.FaceRing.LinearForms

/-!
# Homomorphisms of tori given by matrices

Let `G` be a commutative topological group on which a commutative ring `S` acts by powers: the
circle with `S = ℤ`, or `{1, -1}` with `S = ℤ/2`. A matrix `Λ` with rows in `κ` and columns in `ι`
gives the homomorphism `G^ι → G^κ`, `t ↦ (∏ i, t i ^ Λ j i) j`.

* `PowerGroup S G`: the action of `S` on `G` by continuous powers, with the instances
  `PowerGroup ℤ Circle` and `PowerGroup (ZMod 2) ℤˣ`.
* `matrixHom Λ`: the homomorphism, with `matrixHom_mul` and `matrixHom_one`.
* `characterKernel G Λ`: its kernel.
* `eq_one_of_mem_characterKernel`: if the columns of `Λ` in `σ` are a part of a basis (`SpansFace`),
  then an element of the kernel that is trivial outside `σ` is trivial.
* `existsUnique_mem_characterKernel`: if `σ` has as many elements as `Λ` has rows, the projection of
  the kernel to the coordinates outside `σ` is bijective, and `surjective_matrixHom`.
-/

@[expose] public section

open TopComb.FaceRing

namespace TopComb.QuasitoricManifolds

/-- A commutative topological group with a commutative ring `S` of continuous exponents. -/
class PowerGroup (S G : Type*) [CommRing S] [CommGroup G] [TopologicalSpace G] extends
    Module S (Additive G) where
  continuous_smul_const : ∀ s : S, Continuous fun g : G => (s • Additive.ofMul g).toMul

noncomputable instance : PowerGroup ℤ Circle where
  continuous_smul_const s := continuous_zpow s

instance : PowerGroup (ZMod 2) ℤˣ where
  continuous_smul_const _ := continuous_of_discreteTopology

section PowerGroup

variable {S G : Type*} [CommRing S] [CommGroup G] [TopologicalSpace G] [PowerGroup S G]

variable (G) in
/-- The power map `g ↦ g ^ s` as a continuous homomorphism. -/
def powHom (s : S) : G →ₜ* G where
  toFun g := (s • Additive.ofMul g).toMul
  map_one' := congrArg Additive.toMul (smul_zero s)
  map_mul' g h := congrArg Additive.toMul (smul_add s (Additive.ofMul g) (Additive.ofMul h))
  continuous_toFun := PowerGroup.continuous_smul_const s

@[simp]
theorem powHom_one (g : G) : powHom G (1 : S) g = g :=
  congrArg Additive.toMul (one_smul S (Additive.ofMul g))

@[simp]
theorem powHom_zero (g : G) : powHom G (0 : S) g = 1 :=
  congrArg Additive.toMul (zero_smul S (Additive.ofMul g))

theorem powHom_add (s t : S) (g : G) : powHom G (s + t) g = powHom G s g * powHom G t g :=
  congrArg Additive.toMul (add_smul s t (Additive.ofMul g))

theorem powHom_mul (s t : S) (g : G) : powHom G (s * t) g = powHom G s (powHom G t g) :=
  congrArg Additive.toMul (mul_smul s t (Additive.ofMul g))

theorem powHom_sum {α : Type*} (u : Finset α) (s : α → S) (g : G) :
    powHom G (∑ a ∈ u, s a) g = ∏ a ∈ u, powHom G (s a) g := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | insert a u ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, powHom_add, ih]

@[simp]
theorem powHom_int (n : ℤ) (z : Circle) : powHom Circle n z = z ^ n := rfl

end PowerGroup

section Matrix

variable {S : Type*} [CommRing S] {ι κ μ : Type*} [Fintype ι]
  (G : Type*) [CommGroup G] [TopologicalSpace G] [PowerGroup S G]

section Hom

variable [IsTopologicalGroup G]

/-- The homomorphism `G^ι → G^κ`, `t ↦ (∏ i, t i ^ Λ j i) j`, of a matrix `Λ`. -/
def matrixHom (Λ : Matrix κ ι S) : (ι → G) →ₜ* (κ → G) where
  toFun t j := ∏ i, powHom G (Λ j i) (t i)
  map_one' := funext fun j => Finset.prod_eq_one fun i _ => map_one (powHom G (Λ j i))
  map_mul' s t := funext fun j => by
    simp only [Pi.mul_apply, map_mul, Finset.prod_mul_distrib]
  continuous_toFun := continuous_pi fun j => continuous_finsetProd _ fun i _ =>
    (powHom G (Λ j i)).continuous_toFun.comp (continuous_apply i)

theorem matrixHom_apply (Λ : Matrix κ ι S) (t : ι → G) (j : κ) :
    matrixHom G Λ t j = ∏ i, powHom G (Λ j i) (t i) := rfl

@[simp]
theorem matrixHom_one [DecidableEq ι] (t : ι → G) : matrixHom G (1 : Matrix ι ι S) t = t := by
  funext j
  rw [matrixHom_apply, Finset.prod_eq_single j]
  · rw [Matrix.one_apply_eq, powHom_one]
  · intro i _ hi
    rw [Matrix.one_apply_ne hi.symm, powHom_zero]
  · exact fun h => absurd (Finset.mem_univ j) h

/-- The homomorphism of a product of matrices is the composition. -/
theorem matrixHom_mul [Fintype κ] (N : Matrix μ κ S) (Λ : Matrix κ ι S) (t : ι → G) :
    matrixHom G (N * Λ) t = matrixHom G N (matrixHom G Λ t) := by
  funext j
  simp only [matrixHom_apply, Matrix.mul_apply, powHom_sum, map_prod, powHom_mul]
  exact Finset.prod_comm

/-- The kernel of the homomorphism `G^ι → G^κ` of a matrix. -/
def characterKernel (Λ : Matrix κ ι S) : Subgroup (ι → G) := (matrixHom G Λ).toMonoidHom.ker

variable {G}

theorem mem_characterKernel {Λ : Matrix κ ι S} {t : ι → G} :
    t ∈ characterKernel G Λ ↔ matrixHom G Λ t = 1 := Iff.rfl

theorem isClosed_characterKernel [T1Space G] (Λ : Matrix κ ι S) :
    IsClosed (characterKernel G Λ : Set (ι → G)) :=
  isClosed_singleton.preimage (matrixHom G Λ).continuous_toFun

/-- For an element that is trivial outside `σ` only the columns in `σ` matter. -/
theorem matrixHom_eq_submatrix (Λ : Matrix κ ι S) (σ : Finset ι) {t : ι → G}
    (ht : ∀ i ∉ σ, t i = 1) :
    matrixHom G Λ t = matrixHom G (Λ.submatrix id ((↑) : σ → ι)) fun i => t i := by
  funext j
  rw [matrixHom_apply, matrixHom_apply, ← Finset.prod_subset (Finset.subset_univ σ),
    ← Finset.prod_coe_sort σ]
  · rfl
  · intro i _ hi
    rw [ht i hi, map_one]

end Hom

variable {G} [IsTopologicalGroup G] {d : ℕ} {Λ : Matrix (Fin d) ι S} {σ : Finset ι}

/-- If the columns of `Λ` in `σ` are a part of a basis, an element of the kernel that is trivial
outside `σ` is trivial. -/
theorem eq_one_of_mem_characterKernel (h : SpansFace Λ σ) {t : ι → G}
    (ht : t ∈ characterKernel G Λ) (hσ : ∀ i ∉ σ, t i = 1) : t = 1 := by
  classical
  obtain ⟨N, hN⟩ := spansFace_iff.mp h
  have h₁ : (fun i : σ => t i) = 1 := by
    rw [← matrixHom_one (S := S) G fun i : σ => t i, ← hN, matrixHom_mul,
      ← matrixHom_eq_submatrix Λ σ hσ, mem_characterKernel.mp ht, map_one]
  funext i
  by_cases hi : i ∈ σ
  · exact congrFun h₁ ⟨i, hi⟩
  · exact hσ i hi

/-- If the columns of `Λ` in `σ` are a basis, then every element of `G^d` is the image of an element
of `G^ι` with given coordinates outside `σ`. -/
theorem exists_matrixHom_eq (h : SpansFace Λ σ) (hσ : σ.card = d) (u : ι → G) (w : Fin d → G) :
    ∃ t : ι → G, matrixHom G Λ t = w ∧ ∀ i ∉ σ, t i = u i := by
  classical
  obtain ⟨N, hN⟩ := spansFace_iff.mp h
  have hN' : Λ.submatrix id ((↑) : σ → ι) * N = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv (σ.equivFinOfCardEq hσ)).mp hN
  let u' : ι → G := fun i => if i ∈ σ then 1 else u i
  let v : σ → G := matrixHom G N (w / matrixHom G Λ u')
  let t' : ι → G := fun i => if hi : i ∈ σ then v ⟨i, hi⟩ else 1
  have ht' : ∀ i ∉ σ, t' i = 1 := fun i hi => dite_eq_right hi
  have h₁ : matrixHom G Λ t' = w / matrixHom G Λ u' := by
    rw [matrixHom_eq_submatrix Λ σ ht']
    have : (fun i : σ => t' i) = v := funext fun i => dite_eq_left i.2
    rw [this, ← matrixHom_mul, hN', matrixHom_one]
  refine ⟨t' * u', ?_, fun i hi => ?_⟩
  · rw [map_mul, h₁, div_mul_cancel]
  · rw [Pi.mul_apply, ht' i hi, one_mul]
    exact ite_eq_right hi

theorem surjective_matrixHom (h : SpansFace Λ σ) (hσ : σ.card = d) :
    Function.Surjective (matrixHom G Λ) := fun w =>
  let ⟨t, ht, _⟩ := exists_matrixHom_eq h hσ 1 w
  ⟨t, ht⟩

/-- If the columns of `Λ` in `σ` are a basis, then the coordinates outside `σ` of an element of the
kernel can be prescribed, and they determine the element. -/
theorem existsUnique_mem_characterKernel (h : SpansFace Λ σ) (hσ : σ.card = d) (u : ι → G) :
    ∃! t : ι → G, t ∈ characterKernel G Λ ∧ ∀ i ∉ σ, t i = u i := by
  obtain ⟨t, ht, hu⟩ := exists_matrixHom_eq h hσ u 1
  refine ⟨t, ⟨ht, hu⟩, fun s hs => ?_⟩
  refine div_eq_one.mp (eq_one_of_mem_characterKernel h (div_mem hs.1 ht) fun i hi => ?_)
  rw [Pi.div_apply, hs.2 i hi, hu i hi, div_self']

variable (G Λ σ) in
/-- The element of the kernel with the coordinates `u i`, `i ∉ σ`, by a formula that is continuous
in `u`; `N` is the inverse of the square matrix of the columns in `σ`. -/
def kernelExtend [DecidableEq ι] (N : Matrix σ (Fin d) S) (u : ι → G) : ι → G := fun i =>
  if hi : i ∈ σ then
    (matrixHom G N (matrixHom G Λ fun j => if j ∈ σ then 1 else u j) ⟨i, hi⟩)⁻¹ else u i

theorem continuous_kernelExtend [DecidableEq ι] (N : Matrix σ (Fin d) S) :
    Continuous (kernelExtend G Λ σ N) := by
  refine continuous_pi fun i => ?_
  unfold kernelExtend
  by_cases hi : i ∈ σ
  · simp only [hi, dite_true]
    refine Continuous.inv ((continuous_apply _).comp ((matrixHom G N).continuous_toFun.comp
      ((matrixHom G Λ).continuous_toFun.comp (continuous_pi fun j => ?_))))
    by_cases hj : j ∈ σ
    · simp only [hj, ite_true]; exact continuous_const
    · simp only [hj, ite_false]; exact continuous_apply j
  · simp only [hi, dite_false]
    exact continuous_apply i

theorem kernelExtend_of_notMem [DecidableEq ι] (N : Matrix σ (Fin d) S) (u : ι → G) {i : ι}
    (hi : i ∉ σ) : kernelExtend G Λ σ N u i = u i := dite_eq_right hi

theorem kernelExtend_mem [DecidableEq ι] {N : Matrix σ (Fin d) S}
    (hN : N * Λ.submatrix id ((↑) : σ → ι) = 1) (hσ : σ.card = d) (u : ι → G) :
    kernelExtend G Λ σ N u ∈ characterKernel G Λ := by
  have hN' : Λ.submatrix id ((↑) : σ → ι) * N = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv (σ.equivFinOfCardEq hσ)).mp hN
  let u' : ι → G := fun i => if i ∈ σ then 1 else u i
  let v : ι → G := fun i => if hi : i ∈ σ then (matrixHom G N (matrixHom G Λ u') ⟨i, hi⟩)⁻¹ else 1
  have hv : ∀ i ∉ σ, v i = 1 := fun i hi => dite_eq_right hi
  have h₁ : matrixHom G Λ v = (matrixHom G Λ u')⁻¹ := by
    rw [matrixHom_eq_submatrix Λ σ hv]
    have : (fun i : σ => v i) = (matrixHom G N (matrixHom G Λ u'))⁻¹ :=
      funext fun i => dite_eq_left i.2
    rw [this, map_inv, ← matrixHom_mul, hN', matrixHom_one]
  have h₂ : kernelExtend G Λ σ N u = v * u' := by
    funext i
    by_cases hi : i ∈ σ
    · simp only [kernelExtend, hi, dite_true, Pi.mul_apply, v, u', ite_true, mul_one]
    · simp only [kernelExtend, hi, dite_false, Pi.mul_apply, v, u', ite_false, one_mul]
  rw [mem_characterKernel, h₂, map_mul, h₁, inv_mul_cancel]

end Matrix

end TopComb.QuasitoricManifolds
