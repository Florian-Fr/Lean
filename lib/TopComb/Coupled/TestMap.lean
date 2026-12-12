module

public import TopComb.Coupled.Basic
public import TopComb.Embedding.Constraint
public import TopComb.Index.Crosspolytope
public import TopComb.Index.Products.Hopf

@[expose] public section

/-!
# Coupled nonembeddability from nonface colorings

The constraint-map argument of Theorem 4.7 of arXiv:2107.09816. A map on a product of
complexes extends to the product of their ambient vector spaces. Its rectangular difference
on scaled rows of two deleted joins is odd in each factor. The two constraint maps force
the four rows to lie in the complexes, where a zero gives a discrete parallelogram.
-/

noncomputable section

open Topology

namespace TopComb.Coupled

open Examples TopComb.Embedding

local notation "E" d:max => EuclideanSpace ℝ (Fin d)

/-- A continuous map on a product of finite complexes extends to the ambient product.
The extension step in Theorem 4.7 of arXiv:2107.09816. -/
theorem exists_product_extension {N M d : ℕ} (K : Cx N) (L : Cx M)
    (F : C(K.space × L.space, E d)) :
    ∃ G : C((Fin (N+1) → ℝ) × (Fin (M+1) → ℝ), E d),
      ∀ (x : K.space) (y : L.space), G (x.val, y.val) = F (x, y) := by
  let e : K.space × L.space → (Fin (N+1) → ℝ) × (Fin (M+1) → ℝ) :=
    Prod.map Subtype.val Subtype.val
  have he : IsClosedEmbedding e :=
    K.isClosed_space.isClosedEmbedding_subtypeVal.prodMap
      L.isClosed_space.isClosedEmbedding_subtypeVal
  let f : C(K.space × L.space, Fin d → ℝ) :=
    ⟨fun z => WithLp.ofLp (F z), (PiLp.continuous_ofLp 2 _).comp F.continuous⟩
  obtain ⟨g, hg⟩ := f.exists_extension he
  refine ⟨⟨fun z => WithLp.toLp 2 (g z),
    (PiLp.continuous_toLp 2 _).comp g.continuous⟩, ?_⟩
  intro x y
  exact congrArg (WithLp.toLp 2) (DFunLike.congr_fun hg (x, y))

/-- The test map associated to two nonface colorings, with its zero-set interpretation.
Its target blocks are ordered as `V₋₋`, `V₋₊`, `V₊₋`. This is the construction of
Theorem 4.7 of arXiv:2107.09816. -/
theorem exists_rectangular_testMap {N M d c₁ c₂ : ℕ} (K : Cx N) (L : Cx M)
    (hc₁ : (kneserGraph K.nonfaces).Colorable c₁)
    (hc₂ : (kneserGraph L.nonfaces).Colorable c₂)
    (f : C(K.space × L.space, E d)) :
    ∃ T : C(Sphere N × Sphere M, E d × E (c₁+1) × E (c₂+1)),
      (∀ x y, T (-x, y) = (-(T (x, y)).1, -(T (x, y)).2.1, (T (x, y)).2.2)) ∧
      (∀ x y, T (x, -y) = (-(T (x, y)).1, (T (x, y)).2.1, -(T (x, y)).2.2)) ∧
      ∀ z, T z = 0 → ∃ x₁ x₂ : K.space, ∃ y₁ y₂ : L.space,
        Disjoint (supp x₁.val) (supp x₂.val) ∧
        Disjoint (supp y₁.val) (supp y₂.val) ∧
        rectangularDifference f x₁ x₂ y₁ y₂ = 0 := by
  obtain ⟨Ψ₁, hodd₁, hzero₁⟩ := exists_constraint_map K hc₁
  obtain ⟨Ψ₂, hodd₂, hzero₂⟩ := exists_constraint_map L hc₂
  obtain ⟨G, hG⟩ := exists_product_extension K L f
  let ψ₁ : C(Sphere N, E (c₁+1)) := Ψ₁.comp (sphereToDeletedJoin N)
  let ψ₂ : C(Sphere M, E (c₂+1)) := Ψ₂.comp (sphereToDeletedJoin M)
  have hswap (n : ℕ) (x : Sphere n) :
      sphereToDeletedJoin n (-x) = deletedJoinSwap (sphereToDeletedJoin n x) :=
    Subtype.ext (sphereToDeletedJoin_neg n x)
  have hψ₁ (x : Sphere N) : ψ₁ (-x) = -ψ₁ x := by
    change Ψ₁ (sphereToDeletedJoin N (-x)) = -Ψ₁ (sphereToDeletedJoin N x)
    rw [hswap, hodd₁]
  have hψ₂ (y : Sphere M) : ψ₂ (-y) = -ψ₂ y := by
    change Ψ₂ (sphereToDeletedJoin M (-y)) = -Ψ₂ (sphereToDeletedJoin M y)
    rw [hswap, hodd₂]
  let row₁ (i : Fin 2) (z : Sphere N × Sphere M) :=
    (2 : ℝ) • (sphereToDeletedJoin N z.1).val i
  let row₂ (i : Fin 2) (z : Sphere N × Sphere M) :=
    (2 : ℝ) • (sphereToDeletedJoin M z.2).val i
  have hr₁ (i : Fin 2) : Continuous (row₁ i) :=
    (((continuous_apply i).comp continuous_subtype_val).comp
      ((sphereToDeletedJoin N).continuous.comp continuous_fst)).const_smul (2 : ℝ)
  have hr₂ (i : Fin 2) : Continuous (row₂ i) :=
    (((continuous_apply i).comp continuous_subtype_val).comp
      ((sphereToDeletedJoin M).continuous.comp continuous_snd)).const_smul (2 : ℝ)
  let D : C(Sphere N × Sphere M, E d) :=
    ⟨fun z => rectangularDifference G (row₁ 0 z) (row₁ 1 z) (row₂ 0 z) (row₂ 1 z),
      (((G.continuous.comp ((hr₁ 0).prodMk (hr₂ 0))).add
        (G.continuous.comp ((hr₁ 1).prodMk (hr₂ 1)))).sub
        (G.continuous.comp ((hr₁ 0).prodMk (hr₂ 1)))).sub
        (G.continuous.comp ((hr₁ 1).prodMk (hr₂ 0)))⟩
  have hD₁ (x : Sphere N) (y : Sphere M) : D (-x, y) = -D (x, y) := by
    simp only [D, ContinuousMap.coe_mk, row₁, row₂, hswap,
      deletedJoinSwap_zero, deletedJoinSwap_one, rectangularDifference]
    abel
  have hD₂ (x : Sphere N) (y : Sphere M) : D (x, -y) = -D (x, y) := by
    simp only [D, ContinuousMap.coe_mk, row₁, row₂, hswap,
      deletedJoinSwap_zero, deletedJoinSwap_one, rectangularDifference]
    abel
  let T : C(Sphere N × Sphere M, E d × E (c₁+1) × E (c₂+1)) :=
    ⟨fun z => (D z, ψ₁ z.1, ψ₂ z.2),
      D.continuous.prodMk ((ψ₁.continuous.comp continuous_fst).prodMk
        (ψ₂.continuous.comp continuous_snd))⟩
  refine ⟨T, ?_, ?_, ?_⟩
  · intro x y
    exact Prod.ext (hD₁ x y) (Prod.ext (hψ₁ x) rfl)
  · intro x y
    exact Prod.ext (hD₂ x y) (Prod.ext rfl (hψ₂ y))
  · intro z hz
    have hD : D z = 0 := congrArg Prod.fst hz
    have h₁ : ψ₁ z.1 = 0 := congrArg (fun w => w.2.1) hz
    have h₂ : ψ₂ z.2 = 0 := congrArg (fun w => w.2.2) hz
    let u := sphereToDeletedJoin N z.1
    let v := sphereToDeletedJoin M z.2
    obtain ⟨_, _, hK₀, hK₁⟩ := hzero₁ u h₁
    obtain ⟨_, _, hL₀, hL₁⟩ := hzero₂ v h₂
    let x₁ : K.space := ⟨(2 : ℝ) • u.val 0, hK₀⟩
    let x₂ : K.space := ⟨(2 : ℝ) • u.val 1, hK₁⟩
    let y₁ : L.space := ⟨(2 : ℝ) • v.val 0, hL₀⟩
    let y₂ : L.space := ⟨(2 : ℝ) • v.val 1, hL₁⟩
    have hdisjK : Disjoint (supp x₁.val) (supp x₂.val) := by
      change Disjoint (supp ((2 : ℝ) • u.val 0)) (supp ((2 : ℝ) • u.val 1))
      rw [supp_smul (by norm_num), supp_smul (by norm_num)]
      exact u.property.2.2 0 1 (by decide)
    have hdisjL : Disjoint (supp y₁.val) (supp y₂.val) := by
      change Disjoint (supp ((2 : ℝ) • v.val 0)) (supp ((2 : ℝ) • v.val 1))
      rw [supp_smul (by norm_num), supp_smul (by norm_num)]
      exact v.property.2.2 0 1 (by decide)
    refine ⟨x₁, x₂, y₁, y₂, hdisjK, hdisjL, ?_⟩
    change G (x₁.val, y₁.val) + G (x₂.val, y₂.val) -
      G (x₁.val, y₂.val) - G (x₂.val, y₁.val) = 0 at hD
    rw [hG, hG, hG, hG] at hD
    exact hD

/-- The two-coloring obstruction of Theorem 4.7 of arXiv:2107.09816, expressed as
the existence of a discrete parallelogram for each continuous map. -/
theorem exists_discrete_parallelogram_of_coloring {N M d c₁ c₂ : ℕ}
    (K : Cx N) (L : Cx M)
    (hc₁ : (kneserGraph K.nonfaces).Colorable c₁)
    (hc₂ : (kneserGraph L.nonfaces).Colorable c₂)
    (h₁ : c₁+1 ≤ N) (h₂ : c₂+1 ≤ M)
    (hd : N+M = d+(c₁+1)+(c₂+1))
    (hbits : DisjointBits (N-(c₁+1)) (M-(c₂+1)))
    (f : C(K.space × L.space, E d)) :
    ∃ x₁ x₂ : K.space, ∃ y₁ y₂ : L.space,
      Disjoint (supp x₁.val) (supp x₂.val) ∧
      Disjoint (supp y₁.val) (supp y₂.val) ∧
      rectangularDifference f x₁ x₂ y₁ y₂ = 0 := by
  obtain ⟨T, hT₁, hT₂, hz⟩ := exists_rectangular_testMap K L hc₁ hc₂ f
  obtain ⟨z, hzero⟩ := ramos_mixed hd h₁ h₂ hbits T T.continuous hT₁ hT₂
  exact hz z hzero

/-- A pair of nonface colorings obstructs coupled almost-embeddings in the dimension
of Theorem 4.7 of arXiv:2107.09816. -/
theorem not_coupledAlmostEmbeddable_of_coloring {N M d c₁ c₂ : ℕ}
    (K : Cx N) (L : Cx M)
    (hc₁ : (kneserGraph K.nonfaces).Colorable c₁)
    (hc₂ : (kneserGraph L.nonfaces).Colorable c₂)
    (h₁ : c₁+1 ≤ N) (h₂ : c₂+1 ≤ M)
    (hd : N+M = d+(c₁+1)+(c₂+1))
    (hbits : DisjointBits (N-(c₁+1)) (M-(c₂+1))) :
    ¬ CoupledAlmostEmbeddable K L d := by
  rintro ⟨f, hf⟩
  obtain ⟨x₁, x₂, y₁, y₂, hx, hy, hz⟩ :=
    exists_discrete_parallelogram_of_coloring K L hc₁ hc₂ h₁ h₂ hd hbits f
  exact hf x₁ x₂ y₁ y₂ hx hy hz

end TopComb.Coupled
