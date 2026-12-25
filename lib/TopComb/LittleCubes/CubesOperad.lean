module

public import TopComb.LittleCubes.BlockPermutations
public import TopComb.LittleCubes.Cubes

/-!
# The little cubes operad

The spaces `C_d(n)` of `n`-tuples of little `d`-cubes with disjoint interiors form an operad
**`littleCubes`**. The structural map `μ(β₁, …, β_k; α) = α ∘ (β₁ ⊔ ⋯ ⊔ β_k)` puts the cubes of `βᵢ`
into the `i`-th cube of `α`, the unit is the cube `I^d` itself, and the symmetric group acts by
`(c₁, …, c_n) · π = (c_{π(1)}, …, c_{π(n)})`.

* `CubeConfiguration.compose`: the structural map; it is continuous in the usual sense
  (`CubeConfiguration.continuous_compose`), and `CubeConfiguration.toMap_compose` is the formula
  `α ∘ (β₁ ⊔ ⋯ ⊔ β_k)`;
* `isSymmetricFree_littleCubes`: **the little cubes operad is `𝔖`-free**;
* the corresponding left action `σ (c₁, …, c_n) = (c_{σ⁻¹(1)}, …, c_{σ⁻¹(n)})`.

This is Definition 7.8 of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and G. M. Ziegler,
*Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350. The coordinates are
indexed by an arbitrary set `ι` in place of `{1, …, d}`.
-/

@[expose] public section

open Equiv Topology
open MulOpposite (op)

universe w v

namespace TopComb

namespace CubeConfiguration

variable {ι : Type v} {n k : ℕ}

/-! ### The actions of the symmetric group -/

/-- The right action `(c₁, …, c_n) · π = (c_{π(1)}, …, c_{π(n)})`. -/
instance : MulAction (Perm (Fin n))ᵐᵒᵖ (CubeConfiguration ι n) where
  smul π c := ⟨fun i ↦ c.cube (π.unop i), fun _ _ h ↦ c.separated (π.unop.injective.ne h)⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem cube_op_smul (π : Perm (Fin n)) (c : CubeConfiguration ι n) (i : Fin n) :
    (op π • c).cube i = c.cube (π i) := rfl

instance : ContinuousConstSMul (Perm (Fin n))ᵐᵒᵖ (CubeConfiguration ι n) :=
  ⟨fun π ↦ continuous_iff.2 fun i ↦ continuous_cube (π.unop i)⟩

/-- The left action `σ (c₁, …, c_n) = (c_{σ⁻¹(1)}, …, c_{σ⁻¹(n)})`. -/
instance : MulAction (Perm (Fin n)) (CubeConfiguration ι n) where
  smul σ c := op σ⁻¹ • c
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem smul_eq_op_smul (σ : Perm (Fin n)) (c : CubeConfiguration ι n) : σ • c = op σ⁻¹ • c := rfl

theorem cube_smul_apply (σ : Perm (Fin n)) (c : CubeConfiguration ι n) (i : Fin n) :
    (σ • c).cube (σ i) = c.cube i := congrArg c.cube (σ.symm_apply_apply i)

instance : ContinuousConstSMul (Perm (Fin n)) (CubeConfiguration ι n) :=
  ⟨fun σ ↦ continuous_const_smul (op σ⁻¹)⟩

variable (ι) in
/-- The symmetric sequence of the spaces `C_d(n)`. -/
abbrev sequence : SymmetricSequence.{v} := .mk (CubeConfiguration ι)

theorem cube_relabel {m : ℕ} (e : Fin m ≃ Fin n) (c : CubeConfiguration ι n) (i : Fin m) :
    (show CubeConfiguration ι m from (sequence ι).relabel e c).cube i = c.cube (e i) := by
  obtain rfl := Fin.equiv_iff_eq.1 ⟨e⟩
  rfl

/-- The space `C_d(0)` is a point. -/
instance : Unique (CubeConfiguration ι 0) where
  default := ⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  uniq _ := ext fun i ↦ i.elim0

instance : Unique ((sequence ι).obj 0) := inferInstanceAs (Unique (CubeConfiguration ι 0))

/-- The unit `1 ∈ C_d(1)`, which consists of the cube `I^d`. -/
instance : One (CubeConfiguration ι 1) :=
  ⟨⟨fun _ ↦ 1, fun i j h ↦ (h (Subsingleton.elim i j)).elim⟩⟩

theorem cube_one (i : Fin 1) : (1 : CubeConfiguration ι 1).cube i = 1 := rfl

/-! ### The structural map -/

/-- **The structural map** `μ(β₁, …, β_k; α)` of the little cubes operad: the cubes of `βᵢ` are put
into the `i`-th cube of `α`. -/
def compose (n : Fin k → ℕ) (b : ∀ i, CubeConfiguration ι (n i)) (a : CubeConfiguration ι k) :
    CubeConfiguration ι (∑ i, n i) :=
  ⟨fun p ↦ (a.cube (finSigmaFinEquiv.symm p).1).comp ((b _).cube (finSigmaFinEquiv.symm p).2),
    fun p q h ↦ by
      have h' : finSigmaFinEquiv.symm p ≠ finSigmaFinEquiv.symm q :=
        finSigmaFinEquiv.symm.injective.ne h
      beta_reduce
      generalize finSigmaFinEquiv.symm p = p' at h'
      generalize finSigmaFinEquiv.symm q = q' at h'
      obtain ⟨i, j⟩ := p'
      obtain ⟨i', j'⟩ := q'
      by_cases hi : i = i'
      · subst hi
        exact ((b i).separated fun hj ↦ h' (congrArg (Sigma.mk i) hj)).comp_left _
      · exact (a.separated hi).comp _ _⟩

/-- The cube of `μ(β₁, …, β_k; α)` for the letter `(i, j)` is `αᵢ ∘ β_{ij}`. -/
theorem cube_compose (n : Fin k → ℕ) (b : ∀ i, CubeConfiguration ι (n i))
    (a : CubeConfiguration ι k) (i : Fin k) (j : Fin (n i)) :
    (compose n b a).cube (finSigmaFinEquiv ⟨i, j⟩) = (a.cube i).comp ((b i).cube j) := by
  change (a.cube (finSigmaFinEquiv.symm _).1).comp ((b _).cube (finSigmaFinEquiv.symm _).2) = _
  rw [Equiv.symm_apply_apply]

/-- The map `I^d ⊔ ⋯ ⊔ I^d → I^d` of `μ(β₁, …, β_k; α)` is `α ∘ (β₁ ⊔ ⋯ ⊔ β_k)`. -/
theorem toMap_compose (n : Fin k → ℕ) (b : ∀ i, CubeConfiguration ι (n i))
    (a : CubeConfiguration ι k) (i : Fin k) (j : Fin (n i)) (x : ι → unitInterval) :
    (compose n b a).toMap (finSigmaFinEquiv ⟨i, j⟩, x) = a.toMap (i, (b i).toMap (j, x)) := by
  change ((compose n b a).cube _).toMap x = (a.cube i).toMap (((b i).cube j).toMap x)
  rw [cube_compose, LittleCube.toMap_comp]
  rfl

/-- **The structural map is continuous.** -/
theorem continuous_compose (n : Fin k → ℕ) : Continuous
    fun p : (∀ i, CubeConfiguration ι (n i)) × CubeConfiguration ι k ↦ compose n p.1 p.2 := by
  refine continuous_iff.2 fun q ↦ ?_
  obtain ⟨⟨i, j⟩, rfl⟩ := finSigmaFinEquiv.surjective q
  simp only [cube_compose]
  exact ((continuous_cube i).comp continuous_snd).littleCube_comp
    ((continuous_cube j).comp ((continuous_apply i).comp continuous_fst))

end CubeConfiguration

open CubeConfiguration

/-- **The little cubes operad** `C_d`: Definition 7.8 of arXiv:2004.12350, for `ι = {1, …, d}`. -/
def littleCubes (ι : Type v) : TopOperad.{w, v} where
  toSymmetricSequence := sequence ι
  comp := compose
  continuous_comp n := (continuous_compose n).continuousGeneratedBy
  one := (1 : CubeConfiguration ι 1)
  comp_assoc n m c b a := CubeConfiguration.ext fun p ↦ by
    obtain ⟨⟨i, q⟩, rfl⟩ := finSigmaFinEquiv.surjective p
    obtain ⟨⟨j, l⟩, rfl⟩ := finSigmaFinEquiv.surjective q
    rw [cube_relabel, cube_compose, cube_compose]
    refine (congrArg (compose m c (compose n b a)).cube (finSigmaFinEquiv_assoc m i j l)).trans ?_
    rw [cube_compose, cube_compose, LittleCube.comp_assoc]
  comp_one {n} a := CubeConfiguration.ext fun p ↦ by
    obtain ⟨⟨i, j⟩, rfl⟩ := finSigmaFinEquiv.surjective p
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [cube_relabel, cube_compose, cube_one, LittleCube.one_comp]
    exact congrArg a.cube (Fin.ext (finSigmaFinEquiv_one (n := fun _ : Fin 1 ↦ n) ⟨0, j⟩).symm)
  one_comp {k} b := CubeConfiguration.ext fun p ↦ by
    obtain ⟨⟨i, j⟩, rfl⟩ := finSigmaFinEquiv.surjective p
    obtain rfl : j = 0 := Subsingleton.elim _ _
    rw [cube_relabel, cube_compose, cube_one, LittleCube.comp_one]
    refine congrArg b.cube (Fin.ext ?_)
    refine Eq.symm ((finSigmaFinEquiv_apply (n := fun _ : Fin k ↦ 1) ⟨i, 0⟩).trans ?_)
    simp
  comp_smul n b a π := CubeConfiguration.ext fun p ↦ by
    obtain ⟨⟨i, j⟩, rfl⟩ := finSigmaFinEquiv.surjective p
    obtain ⟨i, rfl⟩ := π.symm.surjective i
    rw [cube_relabel, blockPermutation_apply, cube_compose, cube_compose, cube_op_smul,
      Equiv.apply_symm_apply]
  smul_comp n b a σ := CubeConfiguration.ext fun p ↦ by
    obtain ⟨⟨i, j⟩, rfl⟩ := finSigmaFinEquiv.surjective p
    rw [cube_compose, cube_op_smul, cube_op_smul, sumPermutation_apply, cube_compose]

variable {ι : Type v}

/-- **The little cubes operad is `𝔖`-free**: Definition 7.8 of arXiv:2004.12350. -/
theorem isSymmetricFree_littleCubes : (littleCubes.{w} ι).IsSymmetricFree := fun _ π c h ↦
  congrArg op (Equiv.ext fun i ↦ CubeConfiguration.cube_injective c
    (congrArg (fun c : CubeConfiguration ι _ ↦ c.cube i) h) : π.unop = 1)

theorem littleCubes_comp {k : ℕ} (n : Fin k → ℕ) (b : ∀ i, CubeConfiguration ι (n i))
    (a : CubeConfiguration ι k) : (littleCubes.{w} ι).comp n b a = compose n b a := rfl

theorem littleCubes_one : (littleCubes.{w} ι).one = (1 : CubeConfiguration ι 1) := rfl

end TopComb
