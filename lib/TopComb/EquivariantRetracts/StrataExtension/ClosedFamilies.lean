module

public import TopComb.EquivariantRetracts.StrataExtension.Unions

/-!
# Induction over the orbit types of a `G`-ENR

Let `G` be a compact Lie group, `M` a `G`-ENR and `A` a closed invariant subspace which is a
`G`-ENR.

* `TopComb.withTypesIn A Φ`: the invariant subspace of the points which lie in `A` or have orbit
  type in `Φ`.
* `TopComb.IsGENR.withTypesIn`: if `Φ` is closed under passage to larger isotropy groups, this is a
  closed subspace and a `G`-ENR.
* `TopComb.IsGENR.orbitType_induction`: induction over the orbit types of `M ∖ A`, in the order of
  T. tom Dieck, *Transformation Groups*, Sections I.7 and II.4: larger isotropy groups come first.
  In each step the points of one orbit type outside `A` are added to a closed subspace, which
  contains all points of `M` with larger isotropy groups.
-/

@[expose] public section

open Set Topology MulAction TopologicalSpace

namespace TopComb

variable {G : Type*} [Group G] {M : Type*} [MulAction G M]

/-- The invariant subspace of the points of `M` which lie in `A` or have orbit type in `Φ`. -/
def withTypesIn (A : SubMulAction G M) (Φ : Set (OrbitType G)) : SubMulAction G M where
  carrier := {x | x ∈ A ∨ orbitTypeOf G x ∈ Φ}
  smul_mem' g x hx := hx.imp (A.smul_mem g) fun h ↦ by rwa [orbitTypeOf_smul]

theorem mem_withTypesIn {A : SubMulAction G M} {Φ : Set (OrbitType G)} {x : M} :
    x ∈ withTypesIn A Φ ↔ x ∈ A ∨ orbitTypeOf G x ∈ Φ :=
  Iff.rfl

variable [TopologicalSpace G] [CompactSpace G] [TopologicalSpace M]

/-- **Closed families of orbit types.** Let `M` be a `G`-ENR and `Φ` a set of orbit types which
contains, with the type of `H`, the types of all larger subgroups. The points of `M` with type in
`Φ` form a closed set. -/
theorem IsGENR.isClosed_setOf_orbitTypeOf_mem (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hM : IsGENR G M) {Φ : Set (OrbitType G)} (hΦ : IsUpperSet Φ) :
    IsClosed {x : M | orbitTypeOf G x ∈ Φ} := by
  have := hG.isTopologicalGroup
  have := hM.continuousSMul
  have := hM.isENR.metrizableSpace
  have h : {x : M | orbitTypeOf G x ∈ Φ} =
      ⋃ τ ∈ Φ ∩ range (orbitTypeOf G : M → OrbitType G), {x | τ ≤ orbitTypeOf G x} := by
    ext x
    simp only [mem_iUnion]
    exact ⟨fun hx ↦ ⟨_, ⟨hx, x, rfl⟩, le_refl (orbitTypeOf G x)⟩,
      fun ⟨τ, hτ, hx⟩ ↦ hΦ hx hτ.1⟩
  rw [h]
  refine ((hM.finite_range_orbitTypeOf hG).subset inter_subset_right).isClosed_biUnion ?_
  rintro _ ⟨-, y, rfl⟩
  exact isClosed_pointsOfTypeLE (G := G) (H := stabilizer G y)

/-- **Closed families of orbit types relative to a subspace.** Let `M` be a `G`-ENR, `A` a closed
invariant subspace which is a `G`-ENR, and `Φ` a set of orbit types which contains, with the type of
`H`, the types of all larger subgroups. The points which lie in `A` or have type in `Φ` form a
closed subspace, and it is a `G`-ENR. -/
theorem IsGENR.withTypesIn (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hM : IsGENR G M)
    {A : SubMulAction G M} (hA : IsClosed (A : Set M)) (hAG : IsGENR G A) {Φ : Set (OrbitType G)}
    (hΦ : IsUpperSet Φ) :
    IsClosed (TopComb.withTypesIn A Φ : Set M) ∧ IsGENR G (TopComb.withTypesIn A Φ) := by
  have hS := hM.isClosed_setOf_orbitTypeOf_mem hG hΦ
  let S : SubMulAction G M := ⟨{x | orbitTypeOf G x ∈ Φ}, fun g x (hx : _ ∈ Φ) ↦ by
    change orbitTypeOf G (g • x) ∈ Φ
    rwa [orbitTypeOf_smul]⟩
  let C : SubMulAction G M := ⟨{x | x ∈ A ∧ orbitTypeOf G x ∈ Φ}, fun g x hx ↦
    ⟨A.smul_mem g hx.1, S.smul_mem g hx.2⟩⟩
  have hSG : IsGENR G S := hM.of_isClosed_of_forall_le hG S hS fun x hx y hxy ↦
    hΦ (orbitType_mk_mono hxy) hx
  have hCG : IsGENR G C := by
    let C' : SubMulAction G A := ⟨{x | orbitTypeOf G (x : M) ∈ Φ}, fun g x hx ↦ S.smul_mem g hx⟩
    have hC' : IsGENR G C' := hAG.of_isClosed_of_forall_le hG C'
      (hS.preimage continuous_subtype_val) fun x hx y hxy ↦ by
        rw [SubMulAction.stabilizer_of_subMul, SubMulAction.stabilizer_of_subMul] at hxy
        exact hΦ (orbitType_mk_mono hxy) hx
    exact hC'.of_homeomorph
      { toFun := fun x ↦ ⟨x.1.1, x.1.2, x.2⟩
        invFun := fun x ↦ ⟨⟨x.1, x.2.1⟩, x.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop } fun _ _ ↦ rfl
  exact ⟨hA.union hS, hM.union hG hA hS (C := C) rfl rfl hAG hSG hCG⟩

/-- **Induction over the orbit types.** Let `G` be a compact Lie group, `M` a `G`-ENR and `A` a
closed invariant subspace which is a `G`-ENR. Let `P` be a property of invariant subspaces which
holds for `A` and which passes from `B'` to `B` in the following situation: `A ⊆ B' ⊆ B` are closed
`G`-ENRs, `x ∉ A`, `B` consists of `B'` and the points of the orbit type of `x`, the points of this
type in `B'` lie in `A`, and `B'` contains all points of `M` whose isotropy group contains a
conjugate of `G_x` as a proper subgroup. Then `P` holds for `M`. -/
theorem IsGENR.orbitType_induction (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hM : IsGENR G M) {A : SubMulAction G M} (hA : IsClosed (A : Set M)) (hAG : IsGENR G A)
    {P : SubMulAction G M → Prop} (base : P A)
    (step : ∀ (x : M) (B' B : SubMulAction G M), x ∉ A → A ≤ B' → IsClosed (B' : Set M) →
      IsClosed (B : Set M) → IsGENR G B' → IsGENR G B →
      (∀ y, y ∈ B ↔ y ∈ B' ∨ orbitTypeOf G y = orbitTypeOf G x) →
      (∀ y ∈ B', orbitTypeOf G y = orbitTypeOf G x → y ∈ A) →
      (∀ y, orbitTypeOf G x < orbitTypeOf G y → y ∈ B') → P B' → P B) : P ⊤ := by
  have := hG.isTopologicalGroup
  have := hM.continuousSMul
  have := hM.isENR.metrizableSpace
  let T : Set (OrbitType G) := orbitTypeOf G '' (A : Set M)ᶜ
  have hT : T.Finite := (hM.finite_range_orbitTypeOf hG).subset (image_subset_range _ _)
  have key : ∀ (n : ℕ) (Φ : Set (OrbitType G)), IsUpperSet Φ → (Φ ∩ T).ncard = n →
      P (TopComb.withTypesIn A Φ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro Φ hΦ hn
    rcases (Φ ∩ T).eq_empty_or_nonempty with h0 | h0
    · convert base using 1
      ext y
      refine ⟨fun hy ↦ hy.elim id fun hy ↦ ?_, Or.inl⟩
      by_contra hyA
      exact h0.subset ⟨hy, y, hyA, rfl⟩
    obtain ⟨_, ⟨⟨hxΦ, x, hxA, rfl⟩, hmin⟩⟩ :=
      (hT.subset (inter_subset_right (s := Φ))).exists_minimal h0
    have heq : ∀ y, y ∉ A → orbitTypeOf G y ∈ Φ → orbitTypeOf G y ≤ orbitTypeOf G x →
        orbitTypeOf G y = orbitTypeOf G x := fun y hyA hy hyx ↦
      orbitType_mk_eq_of_le_of_le (isClosed_stabilizer_of_continuousSMul y) hyx
        (hmin ⟨hy, y, hyA, rfl⟩ hyx)
    let Φ' : Set (OrbitType G) := {τ ∈ Φ | ¬ τ ≤ orbitTypeOf G x}
    have hΦ' : IsUpperSet Φ' := fun τ τ' hττ' hτ ↦
      ⟨hΦ hττ' hτ.1, fun h ↦ hτ.2 (hττ'.trans h)⟩
    have hlt : (Φ' ∩ T).ncard < n := by
      rw [← hn]
      refine ncard_lt_ncard ⟨inter_subset_inter_left _ (sep_subset _ _), fun h ↦ ?_⟩
        (hT.subset inter_subset_right)
      exact (h ⟨hxΦ, x, hxA, rfl⟩).1.2 (le_refl (orbitTypeOf G x))
    have h1 := hM.withTypesIn hG hA hAG hΦ
    have h2 := hM.withTypesIn hG hA hAG hΦ'
    refine step x _ _ hxA (fun y hy ↦ Or.inl hy) h2.1 h1.1 h2.2 h1.2 (fun y ↦ ⟨?_, ?_⟩) ?_ ?_
      (ih _ hlt Φ' hΦ' rfl)
    · rintro (hy | hy)
      · exact Or.inl (Or.inl hy)
      · by_cases hyA : y ∈ A
        · exact Or.inl (Or.inl hyA)
        · by_cases hle : orbitTypeOf G y ≤ orbitTypeOf G x
          · exact Or.inr (heq y hyA hy hle)
          · exact Or.inl (Or.inr ⟨hy, hle⟩)
    · rintro ((hy | hy) | hy)
      · exact Or.inl hy
      · exact Or.inr hy.1
      · exact Or.inr (hy ▸ hxΦ)
    · rintro y (hy | hy) hyx
      · exact hy
      · exact (hy.2 (hyx ▸ le_refl (orbitTypeOf G y))).elim
    · exact fun y hy ↦ Or.inr ⟨hΦ hy.le hxΦ, fun h ↦ (lt_of_lt_of_le hy h).false⟩
  convert key _ univ isUpperSet_univ rfl using 1
  ext y
  exact iff_of_true trivial (Or.inr trivial)

end TopComb
