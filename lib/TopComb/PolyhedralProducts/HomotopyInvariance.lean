module

public import TopComb.Hocolim.ProjectionCofibration
public import TopComb.PolyhedralProducts.Basic

/-!
# Homotopy invariance of polyhedral products

Let `f i : (X i, A i) → (Y i, B i)` be maps of pairs, for `i` in a finite set, such that the `A i`
and `B i` are closed and their inclusions are cofibrations. If all maps `X i → Y i` and `A i → B i`
are homotopy equivalences, then `(X, A)^K → (Y, B)^K` is a homotopy equivalence, for every
simplicial complex `K` (`TopComb.PolyhedralProducts.exists_homotopyEquiv_map`). No homotopy inverses
of maps of pairs are needed; for homotopy equivalences of pairs see
`TopComb.PolyhedralProducts.homotopyEquivOfPairs`.

The products `∏_{i ∈ σ} X i × ∏_{i ∉ σ} A i` form a finite closed covering of `(X, A)^K` whose
intersections are products of the same form. Finite products of closed cofibrations are cofibrations
(`TopComb.PolyhedralProducts.hasHomotopyExtensionProperty_pi`), and the gluing lemma gives the
result.

## References

* A. Bahri, M. Bendersky, F. R. Cohen, S. Gitler, *The polyhedral product functor: a method of
  decomposition for moment-angle complexes, arrangements and related spaces*, arXiv:0711.4689.
* V. M. Buchstaber, T. E. Panov, *Toric topology*, arXiv:1210.2368, Section 4.2.
-/

@[expose] public section

open Set Topology TauCeti PreAbstractSimplicialComplex
open scoped ContinuousMap

universe u

namespace TopComb.PolyhedralProducts

section Products

variable {ι : Type u} [Finite ι] {X Y : ι → Type u} [∀ i, TopologicalSpace (X i)]
  [∀ i, TopologicalSpace (Y i)]

/-- The product of finitely many closed cofibrations is a cofibration. -/
theorem hasHomotopyExtensionProperty_pi {A : ∀ i, Set (X i)} (hAc : ∀ i, IsClosed (A i))
    (hA : ∀ i, HasHomotopyExtensionProperty (A i)) :
    HasHomotopyExtensionProperty (pi univ A) := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, Nat.card ι = n := ⟨_, rfl⟩
  induction n generalizing ι with
  | zero =>
    have : IsEmpty ι := (Nat.card_eq_zero.mp hn).resolve_right (by simpa using ‹Finite ι›)
    rw [show pi univ A = univ from eq_univ_of_forall fun x i => isEmptyElim i]
    exact isClopen_univ.hasHomotopyExtensionProperty
  | succ n ih =>
    have := Fintype.ofFinite ι
    have : Nonempty ι := (Nat.card_pos_iff.mp (by omega)).1
    let i := Classical.arbitrary ι
    have h := hasHomotopyExtensionProperty_prod (hA i) (hAc i)
      (ih (ι := {j // j ≠ i}) (A := fun j => A j) (fun j => hAc j) (fun j => hA j) (by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
          ← Nat.card_eq_fintype_card, hn, Nat.add_sub_cancel]))
      (isClosed_set_pi fun j _ => hAc j)
    convert h.image (Homeomorph.piSplitAt i X).symm using 1
    ext x
    rw [← Homeomorph.preimage_symm, Homeomorph.symm_symm]
    simp only [mem_pi, mem_univ, true_implies, mem_preimage, mem_prod,
      Homeomorph.piSplitAt_apply]
    refine ⟨fun hx => ⟨hx i, fun j => hx j⟩, fun hx j => ?_⟩
    by_cases hj : j = i
    · exact hj ▸ hx.1
    · exact hx.2 ⟨j, hj⟩

omit [Finite ι] in
/-- The product of the subspaces `A i` is a subspace of the product. -/
def piSubtypeHomeomorph (A : ∀ i, Set (X i)) : pi univ A ≃ₜ ∀ i, A i where
  toFun x i := ⟨x.1 i, x.2 i (mem_univ i)⟩
  invFun x := ⟨fun i => x i, fun i _ => (x i).2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_pi fun i =>
    ((continuous_apply i).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_pi fun i =>
    continuous_subtype_val.comp (continuous_apply i)).subtype_mk _

omit [Finite ι] in
/-- A product of maps that restrict to homotopy equivalences `A i → B i` restricts to a homotopy
equivalence of the products. -/
theorem isHomotopyEquivOn_pi {A : ∀ i, Set (X i)} {B : ∀ i, Set (Y i)} {f : ∀ i, C(X i, Y i)}
    (h : ∀ i, IsHomotopyEquivOn (f i) (A i) (B i)) :
    IsHomotopyEquivOn (ContinuousMap.piMap f) (pi univ A) (pi univ B) := by
  choose e he using h
  refine ⟨((piSubtypeHomeomorph A).toHomotopyEquiv.trans
    (ContinuousMap.HomotopyEquiv.piCongrRight e)).trans
      (piSubtypeHomeomorph B).symm.toHomotopyEquiv, fun x => funext fun i => ?_⟩
  exact he i ⟨x.1 i, x.2 i (mem_univ i)⟩

end Products

variable {ι : Type u} [Finite ι] {X Y : ι → Type u} [∀ i, TopologicalSpace (X i)]
  [∀ i, TopologicalSpace (Y i)] {A : ∀ i, Set (X i)} {B : ∀ i, Set (Y i)}

omit [Finite ι] [∀ i, TopologicalSpace (X i)] in
open Classical in
/-- The intersections of the pieces of a polyhedral product are products. -/
theorem biInter_forall_notMem_eq_pi (J : Finset (Finset ι)) :
    ⋂ σ ∈ J, {x : ∀ i, X i | ∀ i ∉ σ, x i ∈ A i} =
      pi univ fun i => if ∀ σ ∈ J, i ∈ σ then univ else A i := by
  ext x
  simp only [mem_iInter, mem_ofPred_eq, mem_pi, mem_univ, true_implies]
  constructor
  · intro h i
    split_ifs with hi
    · trivial
    · push Not at hi
      obtain ⟨σ, hσ, hi⟩ := hi
      exact h σ hσ i hi
  · intro h σ hσ i hi
    have := h i
    rwa [ite_eq_right fun h' => hi (h' σ hσ)] at this

/-- **Homotopy invariance of polyhedral products.** Let `f i : (X i, A i) → (Y i, B i)` be maps of
pairs of a space and a closed subspace whose inclusion is a cofibration. If the maps `X i → Y i` and
`A i → B i` are homotopy equivalences, then the induced map `(X, A)^K → (Y, B)^K` is a homotopy
equivalence. -/
theorem exists_homotopyEquiv_map (K : PreAbstractSimplicialComplex ι)
    (hAc : ∀ i, IsClosed (A i)) (hBc : ∀ i, IsClosed (B i))
    (hA : ∀ i, HasHomotopyExtensionProperty (A i)) (hB : ∀ i, HasHomotopyExtensionProperty (B i))
    (f : ∀ i, C(X i, Y i)) (h₁ : ∀ i, ∃ e : X i ≃ₕ Y i, e.toFun = f i)
    (h₂ : ∀ i, IsHomotopyEquivOn (f i) (A i) (B i)) :
    ∃ e : polyhedralProduct K A ≃ₕ polyhedralProduct K B,
      e.toFun = map K f fun i => (h₂ i).mapsTo := by
  classical
  have := Fintype.ofFinite ι
  let s : Finset (Finset ι) := (toFinite (augFaces K)).toFinset
  have hs : ∀ {σ}, σ ∈ s ↔ σ ∈ augFaces K := by simp [s]
  have hPA : polyhedralProduct K A = ⋃ σ ∈ s, {x | ∀ i ∉ σ, x i ∈ A i} := by
    simp only [polyhedralProduct_eq_biUnion, hs]
  have hPB : polyhedralProduct K B = ⋃ σ ∈ s, {x | ∀ i ∉ σ, x i ∈ B i} := by
    simp only [polyhedralProduct_eq_biUnion, hs]
  have huniv : ∀ {Z : Type u} [TopologicalSpace Z],
      HasHomotopyExtensionProperty (univ : Set Z) := isClopen_univ.hasHomotopyExtensionProperty
  have hf : ∀ i, IsHomotopyEquivOn (f i) univ univ := fun i => by
    obtain ⟨e, he⟩ := h₁ i
    refine ⟨((Homeomorph.Set.univ _).toHomotopyEquiv.trans e).trans
      (Homeomorph.Set.univ _).symm.toHomotopyEquiv, fun x => ?_⟩
    exact ContinuousMap.congr_fun he x.1
  have key := IsHomotopyEquivOn.biUnion (f := ContinuousMap.piMap f) s
    (fun σ => {x | ∀ i ∉ σ, x i ∈ A i}) (fun σ => {x | ∀ i ∉ σ, x i ∈ B i})
    (fun σ _ => by
      simp only [ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun _ =>
        (hAc i).preimage (continuous_apply i))
    (fun σ _ => by
      simp only [ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun _ =>
        (hBc i).preimage (continuous_apply i))
    (fun J _ _ => by
      rw [biInter_forall_notMem_eq_pi]
      refine hasHomotopyExtensionProperty_pi (fun i => ?_) fun i => ?_ <;> split_ifs
      exacts [isClosed_univ, hAc i, huniv, hA i])
    (fun J _ _ => by
      rw [biInter_forall_notMem_eq_pi]
      refine hasHomotopyExtensionProperty_pi (fun i => ?_) fun i => ?_ <;> split_ifs
      exacts [isClosed_univ, hBc i, huniv, hB i])
    (fun J _ _ => by
      rw [biInter_forall_notMem_eq_pi, biInter_forall_notMem_eq_pi]
      refine isHomotopyEquivOn_pi fun i => ?_
      split_ifs
      exacts [hf i, h₂ i])
  rw [← hPA, ← hPB] at key
  obtain ⟨e, he⟩ := key
  exact ⟨e, ContinuousMap.ext fun x => Subtype.ext (he x)⟩

end TopComb.PolyhedralProducts
