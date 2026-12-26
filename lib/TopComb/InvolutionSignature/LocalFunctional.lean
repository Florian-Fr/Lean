module

public import TopComb.InvolutionSignature.RelativeCup
public import TopComb.FramedManifolds.EndDuality

@[expose] public section

/-!
# Functionals on classes with small support

Let `E` be a subset of `X` and `μ` a functional on `Hⁿ(X, E; k)`. If `Z ⊇ E` is open and `G` is an
open set that contains the complement of `Z`, then `μ` has a value on the classes of
`Hⁿ(G, Z ∩ G; k)`, by excision (`TopComb.InvolutionSignature.localValue`). It does not depend on
the choice of `Z` and `G`.
-/

noncomputable section

open CategoryTheory Limits Set Topology TauCeti
open TopComb.FramedManifolds

namespace TopComb.InvolutionSignature

variable {k : Type} [CommRing k] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {E Z Z' G G' : Set X} {n p q : ℕ}

/-- The inclusion of a subset in a larger one. -/
abbrev inclOf (h : G ⊆ G') : C(G, G') := ⟨Set.inclusion h, continuous_inclusion h⟩

/-- The trace of a subset `Z` of `X` on a subset `G`. -/
abbrev trace (G Z : Set X) : Set G := Subtype.val ⁻¹' Z

theorem mapsTo_inclMap (G Z : Set X) : MapsTo (inclMap G) (trace G Z) Z := fun _ h ↦ h

theorem mapsTo_inclOf (h : G ⊆ G') (Z : Set X) : MapsTo (inclOf h) (trace G Z) (trace G' Z) :=
  fun _ h ↦ h

omit [TopologicalSpace X] in
theorem trace_mono (G : Set X) (h : Z ⊆ Z') : trace G Z ⊆ trace G Z' := fun _ hx ↦ h hx

/-- The restriction `Hⁿ(X, Z; k) → Hⁿ(G, Z ∩ G; k)`. -/
def toOpen (G Z : Set X) (n : ℕ) : PairH k X Z n →ₗ[k] PairH k G (trace G Z) n :=
  pairPull (inclMap G) (mapsTo_inclMap G Z) n

/-- The restriction `Hⁿ(G', Z ∩ G'; k) → Hⁿ(G, Z ∩ G; k)` for `G ⊆ G'`. -/
def shrink (h : G ⊆ G') (Z : Set X) (n : ℕ) :
    PairH k G' (trace G' Z) n →ₗ[k] PairH k G (trace G Z) n :=
  pairPull (inclOf h) (mapsTo_inclOf h Z) n

/-- Restriction in two steps. -/
theorem shrink_toOpen (h : G ⊆ G') (Z : Set X) (n : ℕ) (a : PairH k X Z n) :
    shrink h Z n (toOpen G' Z n a) = toOpen G Z n a :=
  pairPull_pairPull _ _ _ _ _ _

/-- The restriction to an open set commutes with the change of the subset. -/
theorem toOpen_res (G : Set X) (h : Z ⊆ Z') (n : ℕ) (a : PairH k X Z' n) :
    toOpen G Z n (res h n a) = res (trace_mono G h) n (toOpen G Z' n a) :=
  (pairPull_res _ _ h n a).trans (res_pairPull _ (mapsTo_inclMap G Z') (trace_mono G h) n a).symm

/-- The restriction to a smaller set commutes with the change of the subset. -/
theorem shrink_res (hG : G ⊆ G') (h : Z ⊆ Z') (n : ℕ) (a : PairH k G' (trace G' Z') n) :
    shrink hG Z n (res (trace_mono G' h) n a) = res (trace_mono G h) n (shrink hG Z' n a) :=
  (pairPull_res _ _ _ n a).trans
    (res_pairPull _ (mapsTo_inclOf hG Z') (trace_mono G h) n a).symm

/-- **Excision** for two open sets that cover `X`. -/
theorem bijective_toOpen (hG : IsOpen G) (hZ : IsOpen Z) (h : Zᶜ ⊆ G) (n : ℕ) :
    Function.Bijective (toOpen (k := k) G Z n) := by
  have key (K : Set X) (hK : IsClosed K) (hKG : K ⊆ G) :
      Function.Bijective (toOpen (k := k) G Kᶜ n) :=
    bijective_pairPull_of_isOpenEmbedding hG.isOpenEmbedding_subtypeVal hK
      (fun x hx ↦ ⟨⟨x, hKG hx⟩, rfl⟩) _ (fun _ hx ↦ hx) n
  obtain ⟨K, rfl⟩ : ∃ K, Z = Kᶜ := ⟨Zᶜ, (compl_compl Z).symm⟩
  rw [compl_compl] at h
  exact key K (isOpen_compl_iff.1 hZ) h

/-- **Excision** for two open sets that cover `G'`. -/
theorem bijective_shrink (hG : IsOpen G) (hZ : IsOpen Z) (hGG : G ⊆ G') (h : G' \ Z ⊆ G) (n : ℕ) :
    Function.Bijective (shrink (k := k) hGG Z n) := by
  have key (K : Set X) (hK : IsClosed K) (hKG : G' \ Kᶜ ⊆ G) :
      Function.Bijective (shrink (k := k) hGG Kᶜ n) := by
    refine bijective_pairPull_of_isOpenEmbedding (Y := G') (e := inclOf hGG)
      (K := Subtype.val ⁻¹' K) ?_ (hK.preimage continuous_subtype_val)
      (fun x hx ↦ ⟨⟨x, hKG ⟨x.2, fun h ↦ h hx⟩⟩, rfl⟩) _ (fun _ hx ↦ hx) n
    exact IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_inclusion hGG)
      (inclusion_injective hGG) (IsOpen.isOpenMap_inclusion hG hGG)
  obtain ⟨K, rfl⟩ : ∃ K, Z = Kᶜ := ⟨Zᶜ, (compl_compl Z).symm⟩
  exact key K (isOpen_compl_iff.1 hZ) h

/-- **The value of a functional on a class with small support**: `E ⊆ Z`, the sets `Z` and `G` are
open, and `G` contains the complement of `Z`. -/
def localValue (μ : PairH k X E n →ₗ[k] k) (hE : E ⊆ Z) (hZ : IsOpen Z) (hG : IsOpen G)
    (h : Zᶜ ⊆ G) : PairH k G (trace G Z) n →ₗ[k] k :=
  μ ∘ₗ res hE n ∘ₗ (LinearEquiv.ofBijective _ (bijective_toOpen hG hZ h n)).symm.toLinearMap

/-- The value of the restriction of a class of `X`. -/
@[simp]
theorem localValue_toOpen (μ : PairH k X E n →ₗ[k] k) (hE : E ⊆ Z) (hZ : IsOpen Z)
    (hG : IsOpen G) (h : Zᶜ ⊆ G) (a : PairH k X Z n) :
    localValue μ hE hZ hG h (toOpen G Z n a) = μ (res hE n a) :=
  congrArg (fun x ↦ μ (res hE n x))
    ((LinearEquiv.ofBijective _ (bijective_toOpen hG hZ h n)).symm_apply_apply a)

/-- The value does not depend on `Z`. -/
theorem localValue_res (μ : PairH k X E n →ₗ[k] k) (hE : E ⊆ Z) (hZ : IsOpen Z)
    (hG : IsOpen G) (h : Zᶜ ⊆ G) (hZ' : IsOpen Z') (hZZ : Z ⊆ Z') (a : PairH k G (trace G Z') n) :
    localValue μ hE hZ hG h (res (trace_mono G hZZ) n a) =
      localValue μ (hE.trans hZZ) hZ' hG ((compl_subset_compl.2 hZZ).trans h) a := by
  obtain ⟨a, rfl⟩ := (bijective_toOpen hG hZ' ((compl_subset_compl.2 hZZ).trans h) n).2 a
  rw [← toOpen_res G hZZ, localValue_toOpen, localValue_toOpen, res_res hE hZZ]

/-- The value does not depend on `G`. -/
theorem localValue_shrink (μ : PairH k X E n →ₗ[k] k) (hE : E ⊆ Z) (hZ : IsOpen Z)
    (hG : IsOpen G) (h : Zᶜ ⊆ G) (hG' : IsOpen G') (hGG : G ⊆ G') (a : PairH k G' (trace G' Z) n) :
    localValue μ hE hZ hG h (shrink hGG Z n a) = localValue μ hE hZ hG' (h.trans hGG) a := by
  obtain ⟨a, rfl⟩ := (bijective_toOpen hG' hZ (h.trans hGG) n).2 a
  rw [shrink_toOpen, localValue_toOpen, localValue_toOpen]

/-- The restriction to an open set of a product with an absolute class. -/
theorem toOpen_cupPull (h : p + q = n) (a : PairH k X Z q) (y : AbsH k X p) :
    toOpen G Z n (cupPull Z (ContinuousMap.id X) h a y) =
      cupPull (trace G Z) (ContinuousMap.id G) h (toOpen G Z q a) (absPull (inclMap G) p y) :=
  (pairPull_cupPull (inclMap G) (mapsTo_inclMap G Z) (ContinuousMap.id X) h a y).trans
    (cupPull_comp (ContinuousMap.id G) (inclMap G) h (toOpen G Z q a) y)

/-- The restriction to a smaller set of a product with an absolute class. -/
theorem shrink_cupPull (hG : G ⊆ G') (h : p + q = n) (a : PairH k G' (trace G' Z) q)
    (y : AbsH k G' p) :
    shrink hG Z n (cupPull (trace G' Z) (ContinuousMap.id G') h a y) =
      cupPull (trace G Z) (ContinuousMap.id G) h (shrink hG Z q a) (absPull (inclOf hG) p y) :=
  (pairPull_cupPull (inclOf hG) (mapsTo_inclOf hG Z) (ContinuousMap.id G') h a y).trans
    (cupPull_comp (ContinuousMap.id G) (inclOf hG) h (shrink hG Z q a) y)

end TopComb.InvolutionSignature
