module

public import TopComb.Carriers.SimplicialCarrier

/-!
# Section 10: the carrier lemma

A. Björner, *Topological methods*, Lemma 10.1, p. 1848.

A carrier `C` from a simplicial complex `Δ` to a space `T` is an order-preserving map from the faces
of `Δ` to the subsets of `T`; in Lean this is `C : Face Δ →o Set T`. A map `f : ‖Δ‖ → T` is carried
by `C` if `f` maps every closed simplex `σ` into `C σ`; in Lean this is `Carries C f`. The complex
may be infinite. The dimension of a face `σ` is `σ.1.card - 1`.
-/

public section

open Set TopologicalSpace AbstractSimplicialComplex TauCeti.SetLike TopComb TopComb.Carriers

namespace TopologicalMethods

variable {V T : Type*} [TopologicalSpace T] {Δ : AbstractSimplicialComplex V}

omit [TopologicalSpace T] in
/-- **The definition before Lemma 10.1** (p. 1848): a map is carried by `C` if and only if it maps
the closed simplex on every face `σ` into `C σ`. -/
theorem section_10_carries_iff (C : Face Δ →o Set T) (f : Δ.Realization → T) :
    Carries C f ↔ ∀ (σ : Face Δ) (x : Δ.Realization), x.1.support ⊆ σ.1 → f x ∈ C σ :=
  ⟨fun h _ _ hx => h.mem hx, fun h x => h (carrier Δ x) x (carrier_val Δ x).ge⟩

/-- **Lemma 10.1 (i)** (carrier lemma, p. 1848): let `C σ` be `min (k, dim σ)`-connected for every
face `σ` of `Δ`. Two maps `f, g` from the `k`-skeleton of `Δ` to `T` that are carried by `C` are
homotopic. -/
theorem lemma_10_1_i {k : ℕ} (C : Face Δ →o Set T)
    (hC : ∀ σ : Face Δ, IsNConnected (min k (σ.1.card - 1)) (C σ))
    (f g : C((Δ.skeleton k).Realization, T))
    (hf : Carries (restrict (Δ.skeleton_le k) C) f)
    (hg : Carries (restrict (Δ.skeleton_le k) C) g) : f.Homotopic g :=
  let ⟨H, _⟩ := homotopic_skeleton_of_carries hC hf hg
  ⟨H⟩

/-- **Lemma 10.1 (ii)** (carrier lemma, p. 1848): let `C σ` be `min (k, dim σ)`-connected for every
face `σ` of `Δ`. There is a map from the `(k + 1)`-skeleton of `Δ` to `T` that is carried by
`C`. -/
theorem lemma_10_1_ii {k : ℕ} (C : Face Δ →o Set T)
    (hC : ∀ σ : Face Δ, IsNConnected (min k (σ.1.card - 1)) (C σ)) :
    ∃ f : C((Δ.skeleton (k + 1)).Realization, T), Carries (restrict (Δ.skeleton_le (k + 1)) C) f :=
  exists_carries_skeleton hC

/-- **Lemma 10.1 (i) for `k = ∞`** (p. 1848): let `C σ` be contractible for every face `σ` of `Δ`.
Two maps from `‖Δ‖` to `T` that are carried by `C` are homotopic. -/
theorem lemma_10_1_i_contractible (C : Face Δ →o Set T) (hC : ∀ σ, ContractibleSpace (C σ))
    (f g : C(Δ.Realization, T)) (hf : Carries C f) (hg : Carries C g) : f.Homotopic g :=
  homotopic_of_carries_of_contractibleSpace hC hf hg

/-- **Lemma 10.1 (ii) for `k = ∞`** (p. 1848): let `C σ` be contractible for every face `σ` of `Δ`.
There is a map from `‖Δ‖` to `T` that is carried by `C`. -/
theorem lemma_10_1_ii_contractible (C : Face Δ →o Set T) (hC : ∀ σ, ContractibleSpace (C σ)) :
    ∃ f : C(Δ.Realization, T), Carries C f :=
  exists_carries_of_contractibleSpace hC

/-- **Lemma 10.1 (i) for `k = ∞` and connected values** (p. 1848): it is enough that `C σ` is
`dim σ`-connected for every face `σ` of `Δ`. -/
theorem lemma_10_1_i_infinity (C : Face Δ →o Set T)
    (hC : ∀ σ : Face Δ, IsNConnected (σ.1.card - 1) (C σ))
    (f g : C(Δ.Realization, T)) (hf : Carries C f) (hg : Carries C g) : f.Homotopic g :=
  homotopic_of_carries (fun σ => by
    have := isConnBelow_succ_iff_isNConnected'.2 (hC σ)
    rwa [Nat.sub_add_cancel (Finset.card_pos.2 (Δ.isRelLowerSet_faces σ.2).1)] at this) hf hg

/-- **Lemma 10.1 (ii) for `k = ∞` and connected values** (p. 1848): it is enough that `C σ` is
`dim σ`-connected for every face `σ` of `Δ`. -/
theorem lemma_10_1_ii_infinity (C : Face Δ →o Set T)
    (hC : ∀ σ : Face Δ, IsNConnected (σ.1.card - 1) (C σ)) :
    ∃ f : C(Δ.Realization, T), Carries C f :=
  exists_carries fun σ => (isConnBelow_succ_iff_isNConnected'.2 (hC σ)).mono (Nat.le_succ _)

end TopologicalMethods
