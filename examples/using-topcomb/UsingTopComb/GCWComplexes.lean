import TopComb.GCW.Whitehead

/-!
# `G`-CW complexes

Let `G` be a topological group. A relative `G`-CW complex `(X, A)` is a `G`-space `X` with a closed
invariant subset `A` and skeleta `A ⊆ X₀ ⊆ X₁ ⊆ ⋯`, where `Xₙ` arises from the previous one by
attaching cells `G/H × Dⁿ`, `H` a closed subgroup. In the library it is a term of
`TopComb.RelGCWComplex G Set.univ A` (as in Mathlib's `Topology.RelCWComplex`, complexes are subsets
of an ambient space, here all of it). For `A = ∅` it is a `G`-CW complex.

* `TopComb.RelGCWComplex.exists_cellular_homotopy`: every `G`-map between `G`-CW complexes is
  `G`-homotopic to a cellular one; the target can be a relative complex.
* `TopComb.RelGCWComplex.exists_extend_lift_of_isNuEquivalence`: the step of the equivariant
  Whitehead theorem, on extending maps and lifting them through `G`-maps `f : Y → Z` for which the
  maps `Yᴴ → Zᴴ` of fixed point sets are highly connected.
-/

open Set TopComb unitInterval

variable {G X Y : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]

/-- If `X` is a `G`-CW complex of dimension at most `n`, and `(Y, B)` has no cells of dimension at
most `n`, then every `G`-map `X → Y` can be deformed into `B` through `G`-maps. -/
example [IsTopologicalGroup G] {B : Set Y} (KX : RelGCWComplex G (univ : Set X) ∅)
    (KY : RelGCWComplex G (univ : Set Y) B) {n : ℕ} (hX : KX.skeleton n = univ)
    (hY : KY.skeleton n = B) (f : C(X, Y)) (hf : ∀ (g : G) x, f (g • x) = g • f x) :
    ∃ F : C(I × X, Y), (∀ (g : G) t x, F (t, g • x) = g • F (t, x)) ∧ (∀ x, F (0, x) = f x) ∧
      ∀ x, F (1, x) ∈ B := by
  obtain ⟨F, hFG, hF0, hF1⟩ := KX.exists_cellular_homotopy KY f hf
  rw [← hY]
  exact ⟨F, hFG, hF0, fun x => hF1 n x (hX.symm ▸ mem_univ x)⟩

/-- Let `Y` be a `G`-space in which the fixed point set of every closed subgroup is contractible.
Then every `G`-map `A → Y` extends to `X`, for every relative `G`-CW complex `(X, A)`. -/
example {A : Set X} (K : RelGCWComplex G (univ : Set X) A)
    (hY : ∀ H : Subgroup G, IsClosed (H : Set G) → ContractibleSpace (MulAction.fixedPoints H Y))
    (φ : X → Y) (hφ : ContinuousOn φ A) (hφG : ∀ (g : G), ∀ a ∈ A, φ (g • a) = g • φ a) :
    ∃ Φ : C(X, Y), (∀ (g : G) x, Φ (g • x) = g • Φ x) ∧ ∀ a ∈ A, Φ a = φ a := by
  -- the map from `Y` to a point is a homotopy equivalence on all fixed point sets
  let f : C(Y, Unit) := ContinuousMap.const Y ()
  have hf : IsNuEquivalence (G := G) f (fun _ _ => rfl) fun _ => ⊤ := by
    intro H hH m _
    have := hY H hH
    obtain ⟨y, hy⟩ := id_nullhomotopic (MulAction.fixedPoints H Y)
    let e : ContinuousMap.HomotopyEquiv (MulAction.fixedPoints H Y)
        (MulAction.fixedPoints H Unit) :=
      ⟨fixedSetMap f (fun _ _ => rfl) H, ContinuousMap.const _ y, hy.symm,
        by rw [Subsingleton.elim (ContinuousMap.comp _ _) (ContinuousMap.id _)]⟩
    exact e.isWeakHomotopyEquivalence.isNConnected m
  obtain ⟨-, Φ, -, -, -, hc, hG, hΦ, -⟩ := K.exists_extend_lift_of_isNuEquivalence
    (fun _ _ _ _ => le_top) f (fun _ _ => rfl) hf (fun _ => ()) continuousOn_const
    (fun _ _ _ _ => rfl) φ hφ hφG fun _ _ => rfl
  exact ⟨⟨Φ, continuousOn_univ.1 hc⟩, fun g x => hG g x (mem_univ x), hΦ⟩
