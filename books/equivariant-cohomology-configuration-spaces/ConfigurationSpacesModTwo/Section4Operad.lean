module

public import TopComb.ConfigurationProducts.Surjectivity

/-!
# The structural map of the little cubes operad (Section 4.2)

Diagram (64), Lemma 4.7 and Theorem 4.8. The space `C_d(n)` of the little cubes operad is
`CubeConfiguration (Fin d) n` (Definition 7.8), and `C_d(n)/𝔖_n` is
`ConfigurationProducts.UnorderedCubes (Fin d) n`. The space
`(C_d(2^{m-1})/𝔖 × C_d(2^{m-1})/𝔖) ×_{ℤ/2} C_d(2)` is a `ConfigurationProducts.SwapSquare`: the
generator of `ℤ/2` exchanges the two factors and the two cubes of an element of `C_d(2)`
(`theorem_4_8_space`). The map `μ_{d,2^m}` is `ConfigurationProducts.structureMap (Fin d) (m - 1)`
(`theorem_4_8_map`). The statements are formulated for `m + 1` in place of `m ≥ 1`.

In the text Theorem 4.8 is proved with the homology of free `C_d`-spaces, and Theorem 4.1 is a
consequence. Here Theorem 4.8 is deduced from Theorem 4.1: the map `ρ_{d,2^{m+1}}` factors up to
homotopy through `μ_{d,2^{m+1}}` (`diagram_64`), so `μ_{d,2^{m+1}}^*` is injective, and over `𝔽₂` a
map is surjective in homology if and only if it is injective in cohomology.
-/

@[expose] public section

noncomputable section

open TopComb TopComb.Height TopComb.WreathTower TopComb.ConfigurationRestriction
open TopComb.ConfigurationProducts
open TopComb.Geometry (UnorderedEuclidean)
open TopComb.Postnikov (pull)
open scoped ContinuousMap

namespace ConfigurationSpacesModTwo

variable {d m : ℕ}

/-- The space `(X × X) ×_{ℤ/2} C_d(2)`: two triples define the same point if and only if they are
equal, or they differ by the exchange of the two points and of the two cubes. -/
theorem theorem_4_8_space {X : Type} [TopologicalSpace X] (x y x' y' : X)
    (a a' : CubeConfiguration (Fin d) 2) :
    SwapSquare.mk (x, y, a) = SwapSquare.mk (x', y', a') ↔
      (x, y, a) = (x', y', a') ∨ (x, y, a) = (y', x', Equiv.swap (0 : Fin 2) 1 • a') := by
  rw [SwapSquare.mk_eq_mk_iff, neg_one_smul_cubes]

/-- The map `μ_{d,2^{m+1}} : (C_d(2^m)/𝔖 × C_d(2^m)/𝔖) ×_{ℤ/2} C_d(2) → C_d(2^{m+1})/𝔖` is induced
by the structural map `μ(b₁, b₂; a)` of the little cubes operad. The numbers `2^m + 2^m` and
`2^{m+1}` of letters are identified by the relabelling along `finCongr`. -/
theorem theorem_4_8_map (b₁ b₂ : CubeConfiguration (Fin d) (2 ^ m))
    (a : CubeConfiguration (Fin d) 2) :
    structureMap (Fin d) m (SwapSquare.mk (cubesProj _ _ b₁, cubesProj _ _ b₂, a)) =
      cubesProj _ _ ((littleCubes.{0} (Fin d)).relabel (finCongr (two_blocks m).symm)
        ((littleCubes.{0} (Fin d)).comp (fun _ : Fin 2 ↦ 2 ^ m) ![b₁, b₂] a)) :=
  structureMap_mk_eq_comp b₁ b₂ a

/-- **Theorem 4.8**. Let `d ≥ 2` and `m ≥ 0`. The homomorphism
`(μ_{d,2^{m+1}})_* : H_*((C_d(2^m)/𝔖 × C_d(2^m)/𝔖) ×_{ℤ/2} C_d(2); 𝔽₂) → H_*(C_d(2^{m+1})/𝔖; 𝔽₂)`
is an epimorphism. -/
theorem theorem_4_8 (hd : 2 ≤ d) (m i : ℕ) :
    Function.Surjective (pushHomology (structureMap (Fin d) m) i) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by lia : d ≠ 0)
  exact pushHomology_structureMap_surjective (Nat.le_of_succ_le_succ hd) m i

/-- The dual form of **Theorem 4.8**: the homomorphism `(μ_{d,2^{m+1}})^*` in mod-2 cohomology is a
monomorphism for `d ≥ 2`. -/
theorem theorem_4_8_cohomology (hd : 2 ≤ d) (m i : ℕ) :
    Function.Injective (pull (structureMap (Fin d) m) R i) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by lia : d ≠ 0)
  exact pull_structureMap_injective (Nat.le_of_succ_le_succ hd) m i

/-- **Diagram (64)**, for `d = k + 1`. There are homotopy equivalences
`E : (C_d(2^m)/𝔖 × C_d(2^m)/𝔖) ×_{ℤ/2} C_d(2) → (F(ℝ^d,2^m)/𝔖 × F(ℝ^d,2^m)/𝔖) ×_{ℤ/2} S^{d-1}` and
`e : C_d(2^{m+1})/𝔖 → F(ℝ^d,2^{m+1})/𝔖`. The map `e` is induced by the evaluation `ev` at the
centres of the cubes, and `E` by the evaluations and by the map
`r(x₁, x₂) = (x₁ - x₂)/‖x₁ - x₂‖`. The map `ρ_{d,2^{m+1}}` is homotopic to the composition of
`(ρ_{d,2^m} × ρ_{d,2^m}) ×_{ℤ/2} id`, the homotopy inverse of `E`, `μ_{d,2^{m+1}}` and `e`. -/
theorem diagram_64 (k m : ℕ) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 3) :
    ∃ (E : SwapSquare (UnorderedCubes (Fin (k + 1)) (2 ^ m)) (CubeConfiguration (Fin (k + 1)) 2) ≃ₕ
        WreathSquare (UnorderedEuclidean (k + 1) (2 ^ m)) k)
      (e : ∀ n, UnorderedCubes (Fin (k + 1)) n ≃ₕ UnorderedEuclidean (k + 1) n),
      (∀ n c, e n (cubesProj _ n c) =
        Configuration.proj (k + 1) n (evCentres (Fin (k + 1)) n c)) ∧
      (∀ x y a, E (SwapSquare.mk (x, y, a)) = WreathSquare.mk (e _ x, e _ y,
        pairDirection (evCentres (Fin (k + 1)) 2 a))) ∧
      (orbitSphereEpicycles k h0 h1 (m + 1)).Homotopic
        ((((e _).toFun.comp (structureMap (Fin (k + 1)) m)).comp E.symm.toFun).comp
          (WreathSquare.map (orbitSphereEpicycles k h0 h1 m))) :=
  ⟨cubeSquareEquiv k m, unorderedCubesEquiv (k + 1), fun _ c ↦ unorderedCubesEquiv_proj c,
    fun x y a ↦ swapSquareEquiv_mk _ _ x y a,
    orbitSphereEpicycles_homotopic_structureMap k m h0 h1⟩

/-- **Lemma 4.7**, for `d = k + 1`. The assumption on `ρ_{d,2^m}` is the induction hypothesis of the
text. If `(μ_{d,2^{m+1}})^*` is a monomorphism, then `ρ_{d,2^{m+1}}^*` is a monomorphism. The proof
uses diagram (64) and not Theorem 4.1. -/
theorem lemma_4_7 (k m : ℕ) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 3)
    (hρ : ∀ i, Function.Injective (pull (orbitSphereEpicycles k h0 h1 m) R i))
    (hμ : ∀ i, Function.Injective (pull (structureMap (Fin (k + 1)) m) R i)) (i : ℕ) :
    Function.Injective (pull (orbitSphereEpicycles k h0 h1 (m + 1)) R i) :=
  pull_orbitSphereEpicycles_injective_of_structureMap h0 h1 m hρ hμ i

end ConfigurationSpacesModTwo
