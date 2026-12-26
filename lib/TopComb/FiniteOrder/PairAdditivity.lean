module

public import TopComb.CircleBoundaryIndex.CollarCohomology
public import TopComb.FramedSurgery.HighlyConnected
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Cohomology

@[expose] public section

/-!
# Additivity of the index of a pair

Let `W = U ∪ V` with `U`, `V` open, and let `A ⊆ U ∩ V`. The products of the classes of `(W, U)`
with those of `(W, V)` vanish in the cohomology of `(W, A)`, by excision. If
`Hᵐ(W, U) ⊕ Hᵐ(W, V) → Hᵐ(W, A)` is bijective, then the index of `(W, A)` is the sum of the indices
of `(W, U)` and `(W, V)`.

* `TopComb.FiniteOrder.cupPull_eq_zero_of_restrict`: the vanishing of products;
* `TopComb.FiniteOrder.pairIndex_eq_add`: the additivity of the index;
* `TopComb.FiniteOrder.subsingleton_absH_of_disjoint`: the cohomology of a disjoint union;
* `TopComb.FiniteOrder.finiteDimensional_absH_of_collar`: finiteness of the cohomology of a manifold
  with a collared end.
-/

noncomputable section

open Set Function Topology TauCeti Module
open TopComb.FramedManifolds

open scoped Manifold ContDiff

namespace TopComb.FiniteOrder

section Products

variable {k : Type} [CommRing k] {X : Type} [TopologicalSpace X] {p q n : ℕ}

/-- **Products and excision.** Let `U ∪ V = X` with `U`, `V` open. The product of a class of
`(X, U)` with a class of `X` that vanishes on `V` is zero in the cohomology of `(X, U)`. -/
theorem cupPull_eq_zero_of_restrict {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = univ) (h : p + q = n) (a : PairH k X U q) (x : AbsH k X p)
    (hx : absPull (⟨Subtype.val, continuous_subtype_val⟩ : C(V, X)) p x = 0) :
    cupPull U (ContinuousMap.id X) h a x = 0 := by
  let ι : C(V, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hc : ∀ z, z ∈ range ι ∨ z ∈ U := fun z ↦
    (hUV ▸ mem_univ z : z ∈ U ∪ V).symm.imp (fun h ↦ ⟨⟨z, h⟩, rfl⟩) id
  have hb := bijective_pairPull_of_union (k := k) (e := ι) hV.isOpenEmbedding_subtypeVal hU hc
    (A := ι ⁻¹' U) (fun _ ↦ Iff.rfl) n
  refine hb.1 ?_
  have hm : MapsTo ι (ι ⁻¹' U) U := fun _ hx ↦ hx
  have h1 := cupPull_comp (A := ι ⁻¹' U) (ContinuousMap.id V) ι h (pairPull (k := k) ι hm q a) x
  have h2 := pairPull_cupPull ι hm (ContinuousMap.id X) h a x
  refine (h2.trans (h1.trans ?_)).trans (map_zero _).symm
  rw [show absPull ι p x = 0 from hx, map_zero]

variable {U V A : Set X}

theorem mapsTo_id_of_subset (h : A ⊆ U) : MapsTo (ContinuousMap.id X) A U := fun _ hx ↦ h hx

/-- The restriction `Hⁿ(X, U) → Hⁿ(X, A)` for `A ⊆ U`. -/
def restrictPair (h : A ⊆ U) (n : ℕ) : PairH k X U n →ₗ[k] PairH k X A n :=
  pairPull (ContinuousMap.id X) (mapsTo_id_of_subset h) n

theorem restrictPair_pairCup (hA : A ⊆ U) (h : p + q = n) (a : PairH k X U p) (b : PairH k X U q) :
    restrictPair hA n (pairCup U h a b) = pairCup A h (restrictPair hA p a) (restrictPair hA q b) :=
  pairPull_pairCup _ _ h a b

theorem toAbs_restrictPair (h : A ⊆ U) (n : ℕ) (a : PairH k X U n) :
    toAbs A n (restrictPair h n a) = toAbs U n a :=
  (toAbs_pairPull (ContinuousMap.id X) _ n a).trans (absPull_id n _)

/-- The products of the classes of `(X, U)` with those of `(X, V)` vanish in the cohomology of
`(X, A)`. -/
theorem pairCup_restrictPair_eq_zero (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    (hAU : A ⊆ U) (hAV : A ⊆ V) (h : p + q = n) (a : PairH k X U p) (b : PairH k X V q) :
    pairCup A h (restrictPair hAU p a) (restrictPair hAV q b) = 0 := by
  have h1 : pairCup A h (restrictPair hAU p a) (restrictPair hAV q b) =
      cupPull A (ContinuousMap.id X) h (restrictPair hAV q b) (toAbs U p a) := by
    rw [← toAbs_restrictPair hAU]
    rfl
  have h2 := cupPull_eq_zero_of_restrict hV hU ((union_comm V U).trans hUV) h b (toAbs U p a)
    ((absPull_val_eq_zero_iff U p _).2 ⟨a, rfl⟩)
  have h3 := pairPull_cupPull (ContinuousMap.id X) (mapsTo_id_of_subset hAV)
    (ContinuousMap.id X) h b (toAbs U p a)
  rw [h1]
  exact h3.symm.trans ((congrArg _ h2).trans (map_zero _))

end Products

section Index

variable {X : Type} [TopologicalSpace X] {U V A : Set X} {m d : ℕ}

/-- **Additivity of the index of a pair.** Let `U`, `V` be open with `U ∪ V = X`, and let
`A ⊆ U ∩ V` be such that `Hᵐ(X, U; ℝ) ⊕ Hᵐ(X, V; ℝ) → Hᵐ(X, A; ℝ)` is bijective. The index of
`(X, A)` is the sum of the indices of `(X, U)` and `(X, V)`. -/
theorem pairIndex_eq_add (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ) (hAU : A ⊆ U)
    (hAV : A ⊆ V) (h : m + m = d) [FiniteDimensional ℝ (PairH ℝ X U m)]
    [FiniteDimensional ℝ (PairH ℝ X V m)]
    (hb : Bijective ((restrictPair (k := ℝ) hAU m).coprod (restrictPair hAV m)))
    (ν : PairH ℝ X A d →ₗ[ℝ] ℝ) :
    pairIndex A h ν = pairIndex U h (ν ∘ₗ restrictPair hAU d) +
      pairIndex V h (ν ∘ₗ restrictPair hAV d) := by
  let e := LinearEquiv.ofBijective _ hb
  rw [pairIndex, pairIndex, pairIndex, ← quadIndex_prod]
  refine (quadIndex_eq_of_linearEquiv e fun ⟨a, b⟩ ↦ ?_).symm
  have h₁ := pairCup_restrictPair_eq_zero hU hV hUV hAU hAV h a b
  have h₂ := pairCup_restrictPair_eq_zero hV hU ((union_comm V U).trans hUV) hAV hAU h b a
  change ν (pairCup A h (restrictPair hAU m a + restrictPair hAV m b)
    (restrictPair hAU m a + restrictPair hAV m b)) =
    ν (restrictPair hAU d (pairCup U h a a)) + ν (restrictPair hAV d (pairCup V h b b))
  rw [restrictPair_pairCup, restrictPair_pairCup, map_add, LinearMap.map_add₂, LinearMap.map_add₂,
    h₁, h₂,
    add_zero, zero_add, map_add]

end Index

section Disjoint

variable {k : Type} [CommRing k] {X : Type} [TopologicalSpace X]

/-- If the cohomology of two disjoint open sets vanishes in degree `n`, then so does that of the
union. -/
theorem subsingleton_absH_of_disjoint {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = univ) (hd : Disjoint U V) {n : ℕ} (h₁ : Subsingleton (AbsH k U n))
    (h₂ : Subsingleton (AbsH k V n)) : Subsingleton (AbsH k X n) := by
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  obtain ⟨a, rfl⟩ := (absPull_val_eq_zero_iff U n x).1 (Subsingleton.elim _ _)
  let ι : C(V, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hb := bijective_pairPull_of_union (k := k) (e := ι) hV.isOpenEmbedding_subtypeVal hU
    (fun z ↦ (hUV ▸ mem_univ z : z ∈ U ∪ V).symm.imp (fun h ↦ ⟨⟨z, h⟩, rfl⟩) id) (A := ∅)
    (fun x ↦ iff_of_false (fun h ↦ disjoint_left.1 hd h x.2) (notMem_empty _)) n
  have h3 : a = 0 := hb.1 ((bijective_toAbs_empty n).1 (Subsingleton.elim (α := AbsH k V n) _ _))
  rw [h3, map_zero]

/-- The map `Hⁿ(X, A) → Hⁿ(X)` is bijective if the cohomology of `A` vanishes in the degrees `n - 1`
and `n`. -/
theorem bijective_toAbs {A : Set X} {i n : ℕ} (hi : i + 1 = n) (h₁ : Subsingleton (AbsH k A i))
    (h₂ : Subsingleton (AbsH k A n)) : Bijective (toAbs (k := k) A n) :=
  ⟨injective_toAbs A hi, fun x ↦ (absPull_val_eq_zero_iff A n x).1 (Subsingleton.elim _ _)⟩

end Disjoint

section Finite

variable {E X S : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] [T2Space X]
  [SecondCountableTopology X] [TopologicalSpace S]

variable (E) in
include E in
/-- **Finiteness.** The cohomology of a manifold with a collared end is finite-dimensional. -/
theorem finiteDimensional_absH_of_collar (c : OpenCollar X S) (n : ℕ) :
    FiniteDimensional ℝ (AbsH ℝ X n) := by
  obtain ⟨ρ, hρ, hρK⟩ := FramedSurgery.exists_collar_retraction c
  obtain ⟨Y, hKY, hY⟩ := FramedSurgery.exists_superset_finiteCWType E
    (c.isCompact _ (half_pos c.size_pos))
  let r : C(X, Y) := ⟨fun x ↦ ⟨ρ x, hKY (hρK x)⟩, ρ.continuous.subtype_mk _⟩
  have h1 : FiniteDimensional ℝ (AbsH ℝ Y n) := finite_singularCohomology_of_finiteCWType Y ℝ n
  refine Module.Finite.of_surjective (absPull r n) fun x ↦
    ⟨absPull (⟨Subtype.val, continuous_subtype_val⟩ : C(Y, X)) n x, ?_⟩
  obtain ⟨H⟩ := hρ
  rw [absPull_absPull]
  exact (LinearMap.congr_fun (absPull_eq_of_homotopy H n) x).symm.trans (absPull_id n x)

end Finite

end TopComb.FiniteOrder
