module

public import TopComb.LittleCubes.BlockPermutations
public import TopComb.LittleCubes.Evaluation
public import TopComb.LittleCubes.LoopSpaces

/-!
# Section 7.1: operads and the little cubes operad

* Definitions 7.1, 7.4, 7.5 and Lemmas 7.2, 7.6: operads (`TopOperad`), their morphisms
  (`TopOperad.Hom`) and actions (`OperadAction`); Example 7.3: the endomorphism operad
  (`endOperad`).
* Definitions 7.7, 7.8 and Lemma 7.9: the little cubes operad (`littleCubes`), and the evaluation at
  the centres of the cubes.
* Section 7.1.4: the action of the little cubes operad on `Ω^d X`.

The letters of `n₁ + ⋯ + n_k` are the pairs `(i, j)`, numbered by `finSigmaFinEquiv`, and
`relabel e : O(n) → O(m)` is the action of a bijection `e` of the sets of `m` and of `n` letters.
The text works with compactly generated weak Hausdorff spaces. Here the spaces are arbitrary, the
products have the product topology, and the maps are k-continuous (`KContinuous`): the compositions
with continuous maps from compact Hausdorff spaces are continuous. The maps for the little cubes and
for their action on `Ω^d X` are continuous in the usual sense. A morphism of operads preserves the
unit; this is used in Lemma 7.6.
-/

@[expose] public section

noncomputable section

open TopComb Topology
open Equiv (Perm)
open MulOpposite (op)

namespace ConfigurationSpacesModTwo

universe w v u u'

/-! ### Operads -/

section Operads

variable (O : TopOperad.{w, v})

/-- **Definition 7.1** (1), (2): the structural map is associative, and `1 ∈ O(1)` is a unit. The
equalities are those in `O(n)` up to the identifications for equal numbers of letters. -/
theorem definition_7_1_associative_unit {k : ℕ} (n : Fin k → ℕ) (m : Fin (∑ i, n i) → ℕ)
    (c : ∀ p, O.obj (m p)) (b : ∀ i, O.obj (n i)) (a : O.obj k) :
    O.relabel (finCongr (sum_finSigmaFinEquiv m)) (O.comp m c (O.comp n b a)) =
        O.comp _ (fun i ↦ O.comp _ (fun j ↦ c (finSigmaFinEquiv ⟨i, j⟩)) (b i)) a ∧
      O.comp (fun _ : Fin 1 ↦ k) (fun _ ↦ a) O.one =
        O.relabel (finCongr (Fin.sum_univ_one _)) a ∧
      O.comp (fun _ : Fin k ↦ 1) (fun _ ↦ O.one) a = O.relabel (finCongr (by simp)) a :=
  ⟨O.comp_assoc n m c b a, O.comp_one a, O.one_comp a⟩

/-- **Definition 7.1** (3), formula (109): the structural map and the symmetric groups. The
permutation `π_{n₁,…,n_k}` is `blockPermutation n π`, and `(π₁, …, π_k)` is `sumPermutation σ`. -/
theorem definition_7_1_equivariant {k : ℕ} (n : Fin k → ℕ) (b : ∀ i, O.obj (n i)) (a : O.obj k)
    (π : Perm (Fin k)) (σ : ∀ i, Perm (Fin (n i))) :
    O.comp n b (op π • a) = O.relabel (blockPermutation n π)
        (O.comp (fun i ↦ n (π.symm i)) (fun i ↦ b (π.symm i)) a) ∧
      O.comp n (fun i ↦ op (σ i) • b i) a = op (sumPermutation σ) • O.comp n b a :=
  ⟨O.comp_smul n b a π, O.smul_comp n b a σ⟩

/-- **Definition 7.1**: an operad is `𝔖`-free if the actions of the symmetric groups are free. -/
theorem definition_7_1_free : O.IsSymmetricFree ↔
    ∀ (n : ℕ) (π : (Perm (Fin n))ᵐᵒᵖ) (a : O.obj n), π • a = a → π = 1 := Iff.rfl

/-- **Lemma 7.2** (1): the group `𝔖_{n₁,…,n_k;k}` is the product of the wreath products
`𝔖_v ≀ 𝔖_{i(v)}` for the different values `v` of the numbers `nᵢ`, where `i(v)` is the number of
indices `i` with `nᵢ = v`. For numbers in increasing order the `i(v)` are `i₁, i₂ - i₁, …`. -/
theorem lemma_7_2_1 {k : ℕ} (n : Fin k → ℕ) : Nonempty (BlockPerm n ≃* ∀ v : Set.range n,
    ({i // n i = v} → Perm (Fin v)) ⋊[mulAutArrow] Perm {i // n i = v}) :=
  ⟨BlockPerm.equivWreath n⟩

/-- **Lemma 7.2** (1), the action: the element `(π, σ)` maps `(b₁, …, b_k; a)` to
`(b_{π(1)} · σ₁, …, b_{π(k)} · σ_k; a · π)`. It is an action by continuous maps. -/
theorem lemma_7_2_1_action {k : ℕ} (n : Fin k → ℕ) (p : BlockPerm n) (b : ∀ i, O.obj (n i))
    (a : O.obj k) :
    op p • (b, a) = (fun i ↦ O.relabel (p.block i) (b (p.base i)), op p.base • a) ∧
      Continuous fun x : (∀ i, O.obj (n i)) × O.obj k ↦ op p • x :=
  ⟨BlockPerm.op_smul_def p b a, continuous_const_smul (op p)⟩

/-- **Lemma 7.2** (2): the structural map is equivariant with respect to the homomorphism
`𝔖_{n₁,…,n_k;k} → 𝔖_n`, which is injective if all `nᵢ` are positive. -/
theorem lemma_7_2_2 {k : ℕ} (n : Fin k → ℕ) :
    (∀ (p : BlockPerm n) (x : (∀ i, O.obj (n i)) × O.obj k),
      O.comp n (op p • x).1 (op p • x).2 = op (BlockPerm.toPerm p) • O.comp n x.1 x.2) ∧
      ((∀ i, 0 < n i) → Function.Injective (BlockPerm.toPerm (n := n))) :=
  ⟨TopOperad.comp_blockPerm, BlockPerm.toPerm_injective⟩

/-- **Example 7.3**, the structure of the endomorphism operad `End_X`: the elements of `End_X(n)`
are the based maps `X^n → X`, `μ(g₁, …, g_k; f) = f ∘ (g₁ × ⋯ × g_k)`, and
`(f · π)(x₁, …, x_n) = f(x_{π⁻¹(1)}, …, x_{π⁻¹(n)})`. -/
theorem example_7_3 {X : Type u} [TopologicalSpace X] {x₀ : X} {k : ℕ} (n : Fin k → ℕ)
    (g : ∀ i, EndSpace.{w} X x₀ (n i)) (f : EndSpace.{w} X x₀ k) (π : Perm (Fin k))
    (x : Fin (∑ i, n i) → X) (y : Fin k → X) :
    (show EndSpace.{w} X x₀ _ from (endOperad.{w} X x₀).comp n g f) x =
        f (fun i ↦ g i fun j ↦ x (finSigmaFinEquiv ⟨i, j⟩)) ∧
      (op π • f) y = f fun i ↦ y (π.symm i) :=
  ⟨EndSpace.comp_apply n g f x, EndSpace.op_smul_apply π f y⟩

/-- **Example 7.3**: the endomorphism operad is not an `𝔖`-free operad. -/
theorem example_7_3_not_free {X : Type u} [TopologicalSpace X] (x₀ : X) :
    ¬ (endOperad.{w} X x₀).IsSymmetricFree := not_isSymmetricFree_endOperad x₀

/-- **Definition 7.4**: a morphism of operads is equivariant and commutes with the structural maps
and the units. The operads with these morphisms are a category. -/
theorem definition_7_4 {O D : TopOperad.{w, v}} (Φ : O ⟶ D) {k : ℕ} (n : Fin k → ℕ)
    (b : ∀ i, O.obj (n i)) (a : O.obj k) (π : Perm (Fin k)) :
    TopOperad.Hom.toFun Φ k (op π • a) = op π • TopOperad.Hom.toFun Φ k a ∧
      TopOperad.Hom.toFun Φ _ (O.comp n b a) =
        D.comp n (fun i ↦ TopOperad.Hom.toFun Φ _ (b i)) (TopOperad.Hom.toFun Φ k a) ∧
      TopOperad.Hom.toFun Φ 1 O.one = D.one :=
  ⟨TopOperad.Hom.map_smul Φ π a, TopOperad.Hom.map_comp Φ n b a, TopOperad.Hom.map_one Φ⟩

variable {O} {X : Type u} [TopologicalSpace X] {x₀ : X}

/-- **Definition 7.5 and Lemma 7.6**: the actions of `O` on `X`, that is, the morphisms of operads
`O → End_X`, are the families of maps `Θ_n : X^n × O(n) → X` with the properties (1), (2), (3) and
with the inclusion of the base point as `Θ_0`. The correspondence is `Θ_n(x; a) = Θ(a)(x)`. -/
theorem lemma_7_6 : ∃ e : TopOperad.Hom O (endOperad.{w} X x₀) ≃ ActionMaps O X x₀,
    ∀ (Θ : TopOperad.Hom O (endOperad.{w} X x₀)) (n : ℕ) (x : Fin n → X) (a : O.obj n),
      (e Θ).act n x a = (show EndSpace.{w} X x₀ n from Θ.toFun n a) x :=
  ⟨operadActionEquiv, fun _ _ _ _ ↦ rfl⟩

/-- **Lemma 7.6**, the properties (1), (2), (3) of the maps `Θ_n`. -/
theorem lemma_7_6_properties (Θ : ActionMaps O X x₀) :
    (∀ (k : ℕ) (n : Fin k → ℕ) (x : Fin (∑ i, n i) → X) (b : ∀ i, O.obj (n i)) (a : O.obj k),
      Θ.act _ x (O.comp n b a) =
        Θ.act k (fun i ↦ Θ.act (n i) (fun j ↦ x (finSigmaFinEquiv ⟨i, j⟩)) (b i)) a) ∧
      (∀ x : X, Θ.act 1 (fun _ ↦ x) O.one = x) ∧
      ∀ (n : ℕ) (x : Fin n → X) (a : O.obj n) (π : Perm (Fin n)),
        Θ.act n x (op π • a) = Θ.act n (fun i ↦ x (π.symm i)) a :=
  ⟨fun _ n x b a ↦ Θ.act_comp n x b a, Θ.act_one, fun _ x a π ↦ Θ.act_smul x a π⟩

/-- **Lemma 7.6**, the last part: a morphism `f : X → X'` of spaces with an action of `O` satisfies
`f ∘ Θ_n = Θ'_n ∘ (f^n × id)`. -/
theorem lemma_7_6_morphism {X' : Type u'} [TopologicalSpace X'] {x₀' : X'}
    {Θ : OperadAction O X x₀} {Θ' : OperadAction O X' x₀'} {f : X → X'} (hf : Θ.IsMorphism Θ' f)
    (n : ℕ) (x : Fin n → X) (a : O.obj n) :
    f ((operadActionEquiv Θ).act n x a) = (operadActionEquiv Θ').act n (fun i ↦ f (x i)) a :=
  ((Θ.isMorphism_iff Θ' f).1 hf).2.2 n x a

end Operads

/-! ### The little cubes operad -/

section LittleCubes

variable {d n : ℕ}

/-- **Definition 7.7**: the little `d`-cubes are the maps `I^d → I^d` that are products of
increasing affine maps `I → I`. -/
theorem definition_7_7 (f : C(Fin d → unitInterval, Fin d → unitInterval)) :
    (∃ c : LittleCube (Fin d), c.toMap = f) ↔ ∃ a m : Fin d → ℝ, (∀ s, 0 < m s) ∧
      ∀ x s, (f x s : ℝ) = a s + m s * x s := LittleCube.exists_toMap_eq_iff f

/-- **Definition 7.8**, the space `C_d(n)`: the interiors of different cubes are disjoint, and the
topology is the subspace topology of the space of continuous maps `I^d ⊔ ⋯ ⊔ I^d → I^d`. -/
theorem definition_7_8_space : (∀ (c : CubeConfiguration (Fin d) n) (i j : Fin n), i ≠ j →
      Disjoint ((c.cube i).toMap '' LittleCube.openCube (Fin d))
        ((c.cube j).toMap '' LittleCube.openCube (Fin d))) ∧
    IsEmbedding (CubeConfiguration.toMap (ι := Fin d) (n := n)) :=
  ⟨fun c _ _ h ↦ LittleCube.separated_iff.1 (c.separated h), CubeConfiguration.isEmbedding_toMap⟩

/-- **Definition 7.8** (1), (2), (3): the structural map is `α ∘ (β₁ ⊔ ⋯ ⊔ β_k)`, the unit is the
identity of `I^d`, and `(c₁, …, c_n) · π = (c_{π(1)}, …, c_{π(n)})`. -/
theorem definition_7_8_operad {k : ℕ} (n : Fin k → ℕ) (b : ∀ i, CubeConfiguration (Fin d) (n i))
    (a : CubeConfiguration (Fin d) k) (π : Perm (Fin k)) (i : Fin k) (j : Fin (n i))
    (x : Fin d → unitInterval) :
    CubeConfiguration.toMap ((littleCubes.{w} (Fin d)).comp n b a) (finSigmaFinEquiv ⟨i, j⟩, x) =
        a.toMap (i, (b i).toMap (j, x)) ∧
      CubeConfiguration.toMap ((littleCubes.{w} (Fin d)).one) (0, x) = x ∧
      (op π • a).cube i = a.cube (π i) :=
  ⟨CubeConfiguration.toMap_compose n b a i j x,
    DFunLike.congr_fun (LittleCube.toMap_one (ι := Fin d)) x, rfl⟩

/-- **Definition 7.8**: the structural map of the little cubes operad is continuous. -/
theorem definition_7_8_continuous {k : ℕ} (n : Fin k → ℕ) : Continuous
    fun p : (∀ i, CubeConfiguration (Fin d) (n i)) × CubeConfiguration (Fin d) k ↦
      (littleCubes.{w} (Fin d)).comp n p.1 p.2 := CubeConfiguration.continuous_compose n

/-- **Definition 7.8**: the little cubes operad is `𝔖`-free. -/
theorem definition_7_8_free (d : ℕ) : (littleCubes.{w} (Fin d)).IsSymmetricFree :=
  isSymmetricFree_littleCubes

/-- **Lemma 7.9**: the evaluation (110) at the centres of the cubes, `C_d(n) → F(ℝ^d, n)`, is an
`𝔖_n`-equivariant homotopy equivalence. The symmetric group acts from the left on both spaces, by
`(σ x)ᵢ = x_{σ⁻¹(i)}`. -/
theorem lemma_7_9 (d n : ℕ) : ∃ e : EquivariantHomotopyEquiv (Perm (Fin n))
    (CubeConfiguration (Fin d) n)
      (InverseBundle.OrderedConfiguration (EuclideanSpace ℝ (Fin d)) n),
    ∀ (c : CubeConfiguration (Fin d) n) (i : Fin n) (s : Fin d),
      (e c).point i s = (c.cube i).toMap (fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩) s :=
  ⟨cubesEquivConfiguration (Fin d) n, fun c i s ↦ (c.cube i).centre_eq_toMap s⟩

/-- **Section 7.1.4**: the `d`-fold loop space `Ω^d X` is a `C_d`-space. The loop
`Θ_{d,n}(ω₁, …, ω_n; c₁, …, c_n)` is `ωᵢ ∘ cᵢ⁻¹` on the image of `cᵢ`, and it maps the other points
to the base point; the maps `Θ_{d,n}` are continuous. -/
theorem section_7_1_4 {X : Type u} [TopologicalSpace X] (x₀ : X) :
    ∃ Θ : ActionMaps (littleCubes.{w} (Fin d)) (GenLoop (Fin d) X x₀) GenLoop.const,
      ∀ (n : ℕ) (ω : Fin n → GenLoop (Fin d) X x₀) (c : CubeConfiguration (Fin d) n),
        (∀ (i : Fin n) (u : Fin d → unitInterval),
          Θ.act n ω c ((c.cube i).toMap u) = ω i u) ∧
        (∀ z, (∀ i, z ∉ Set.range (c.cube i).toMap) → Θ.act n ω c z = x₀) ∧
        Continuous fun p : (Fin n → GenLoop (Fin d) X x₀) × CubeConfiguration (Fin d) n ↦
          Θ.act n p.1 p.2 :=
  ⟨loopSpaceAction (Fin d) X x₀, fun _ ω c ↦
    ⟨cubesLoop_toMap ω c, fun _ h ↦ cubesLoop_of_notMem ω c h, continuous_cubesLoop⟩⟩

end LittleCubes

end ConfigurationSpacesModTwo
