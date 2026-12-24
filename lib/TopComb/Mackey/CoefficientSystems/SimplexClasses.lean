module

public import TopComb.Mackey.CoefficientSystems.SimplexPairs
public import Mathlib.Algebra.BigOperators.Fin

/-!
# The fundamental classes of simplices in equivariant homology theories

Let `E` be an equivariant homology theory and `S` a pair of discrete `G`-spaces. There are natural
isomorphisms `E_q(S) ≅ E_{q+n}(S × (Δⁿ, ∂Δⁿ))` (`EquivariantHomologyTheory.simplexClass`). Under
the connecting homomorphism of the triple `(Δⁿ⁺¹, ∂Δⁿ⁺¹, F)`, `F` the union of the faces of
codimension two, they correspond to the alternating sum of the faces
(`EquivariantHomologyTheory.simplexBd_simplexSusp`):

`∂ e_{n+1}(m) = ∑ⱼ (-1)ʲ (dʲ)_* e_n(m)`.

The signs come from the degeneracies: `sⁱ dⁱ = sⁱ dⁱ⁺¹ = 1`, while `sⁱ` maps the other faces into
the boundary.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Topology
open Convexity (StdSimplex)

namespace TopComb

universe u w w'

variable {G : Type u} [Group G]

namespace GSpacePair

/-- The map of the pairs `(X, B)` of two triples. -/
def replaceSubMap {P Q : GSpacePair G} (f : P ⟶ Q) {B : Set P.carrier} {B' : Set Q.carrier}
    (hB : ∀ (g : G), ∀ x ∈ B, g • x ∈ B) (hB' : ∀ (g : G), ∀ x ∈ B', g • x ∈ B')
    (h : ∀ x ∈ B, f.toMap x ∈ B') : P.replaceSub B hB ⟶ Q.replaceSub B' hB' :=
  ⟨f.toMap, f.map_smul, fun {x} hx => h x hx⟩

/-- The map of the pairs `(B, A)` of two triples. -/
def innerMap {P Q : GSpacePair G} (f : P ⟶ Q) {B : Set P.carrier} {B' : Set Q.carrier}
    (hB : ∀ (g : G), ∀ x ∈ B, g • x ∈ B) (hB' : ∀ (g : G), ∀ x ∈ B', g • x ∈ B')
    (h : ∀ x ∈ B, f.toMap x ∈ B') : P.inner B hB ⟶ Q.inner B' hB' :=
  ⟨⟨fun x => ⟨f.toMap x.1, h _ x.2⟩, (f.toMap.continuous.comp continuous_subtype_val).subtype_mk _⟩,
    fun g x => Subtype.ext (f.map_smul g x.1), fun {_} hx => f.mapsTo hx⟩

end GSpacePair

open GSpacePair

instance : Subsingleton (StdSimplex ℝ (Fin (0 + 1))) :=
  inferInstanceAs (Subsingleton (StdSimplex ℝ (Fin 1)))

/-- The pair `S` as the product with the simplex of dimension zero. -/
def simplexZeroIso (S : GSpacePair G) : S ≅ simplexPair S (simplexBoundary 0) where
  hom := ⟨⟨fun x => (x, default), TrivialProd.continuous_mk continuous_id continuous_const⟩,
    fun _ _ => rfl, fun hx => .inl hx⟩
  inv := ⟨⟨fun x => x.1, TrivialProd.continuous_fst⟩, fun _ _ => rfl, fun {x} hx => by
    refine hx.resolve_right fun h => ?_
    obtain ⟨i, hi⟩ := mem_simplexBoundary.1 h
    have h1 : x.2.weights i = 1 := StdSimplex.weights_apply_eq_one (X := Fin 1) x.2 i
    exact one_ne_zero (h1.symm.trans hi)⟩
  hom_inv_id := rfl
  inv_hom_id := hom_ext fun x => Prod.ext rfl (Subsingleton.elim _ _)

/-- The degree `q + n`, defined by recursion on `n`. -/
def simplexDegree (q : ℤ) : ℕ → ℤ
  | 0 => q
  | n + 1 => simplexDegree q n + 1

theorem simplexDegree_eq (q : ℤ) (n : ℕ) : simplexDegree q n = q + n := by
  induction n with
  | zero => exact (add_zero q).symm
  | succ n ih => rw [simplexDegree, ih, Nat.cast_succ, add_assoc]

namespace EquivariantHomologyTheory

variable (E : EquivariantHomologyTheory.{u, w} G) (q : ℤ)

/-- The connecting homomorphisms of triples are natural. -/
theorem tripleBd_push {P Q : GSpacePair G} (f : P ⟶ Q) {B : Set P.carrier} {B' : Set Q.carrier}
    (hB : ∀ (g : G), ∀ x ∈ B, g • x ∈ B) (hB' : ∀ (g : G), ∀ x ∈ B', g • x ∈ B')
    (h : ∀ x ∈ B, f.toMap x ∈ B') (x : (E.h (q + 1)).obj (P.replaceSub B hB)) :
    E.push q (innerMap f hB hB' h) (E.tripleBd q P B hB x) =
      E.tripleBd q Q B' hB' (E.push (q + 1) (replaceSubMap f hB hB' h) x) := by
  change E.push q _ (E.push q _ (E.bd q _ x)) = E.push q _ (E.bd q _ (E.push (q + 1) _ x))
  rw [bd_push, push_push, push_push]
  rfl

/-- A map into the subspace induces zero. -/
theorem push_eq_zero_of_mem {P Q : GSpacePair G} (f : P ⟶ Q) (h : ∀ x, f.toMap x ∈ Q.sub)
    (x : (E.h q).obj P) : E.push q f x = 0 := by
  have := E.subsingleton_h_of_sub_eq_univ q
    (P := P.replaceSub univ fun _ _ _ => trivial) rfl
  rw [← toReplaceSub_intoSub f h, ← push_push, Subsingleton.elim (E.push q _ x) 0, map_zero]

/-- **Exactness for a chain of invariant subspaces** `A ⊆ B₁ ⊆ B₂` at `E_{q+1}(B₂, A)`. -/
theorem exact_inner (R : GSpacePair G) {B₁ B₂ : Set R.carrier}
    (h₁ : ∀ (g : G), ∀ x ∈ B₁, g • x ∈ B₁) (h₂ : ∀ (g : G), ∀ x ∈ B₂, g • x ∈ B₂)
    (h : R.sub ⊆ B₁) (h₁₂ : B₁ ⊆ B₂) :
    Function.Exact (E.push (q + 1) (innerMap (𝟙 R) h₁ h₂ h₁₂))
      (E.push (q + 1) (innerMap (R.toReplaceSub B₁ h₁ h) h₂ h₂ fun _ hx => hx)) := by
  let P := R.inner B₂ h₂
  let B : Set P.carrier := {x | x.1 ∈ B₁}
  have hB : ∀ (g : G), ∀ x ∈ B, g • x ∈ B := fun g x hx => h₁ g x.1 hx
  have key := E.exact_triple_middle q P hB fun x hx => h hx
  let κ : P.inner B hB ⟶ R.inner B₁ h₁ :=
    ⟨⟨fun x => ⟨(show B₂ from x.1).1, x.2⟩, ((continuous_subtype_val (p := (· ∈ B₂))).comp
      (continuous_subtype_val (p := (· ∈ B)))).subtype_mk _⟩, fun _ _ => rfl, fun hx => hx⟩
  let κ' : R.inner B₁ h₁ ⟶ P.inner B hB :=
    ⟨⟨fun x => ⟨⟨x.1, h₁₂ x.2⟩, x.2⟩, (continuous_subtype_val.subtype_mk _).subtype_mk _⟩,
      fun _ _ => rfl, fun hx => hx⟩
  intro z
  refine (key z).trans ⟨?_, ?_⟩
  · rintro ⟨y, rfl⟩
    exact ⟨E.push (q + 1) κ y, E.push_push ..⟩
  · rintro ⟨y, rfl⟩
    exact ⟨E.push (q + 1) κ' y, E.push_push ..⟩

section Simplex

variable (S : GSpacePair G) {n : ℕ}

/-- The connecting homomorphism `E_{q+1}(S × (Δⁿ⁺¹, ∂Δⁿ⁺¹)) → E_q(S × (∂Δⁿ⁺¹, F_s))`. -/
def simplexBd (s : Set (Fin (n + 2))) :
    (E.h (q + 1)).obj (simplexPair S (simplexBoundary (n + 1))) →+
      (E.h q).obj (facesPair S s univ) :=
  E.tripleBd q (simplexPair S (simplexFaces s)) (simplexPair S (simplexBoundary (n + 1))).sub
    (simplexPair_smul_mem S _)

theorem subsingleton_simplexHorn (n : ℕ) :
    Subsingleton ((E.h q).obj (simplexPair S (simplexHorn n))) := by
  obtain ⟨f, hf, h⟩ := simplexContraction S n
  refine subsingleton_of_forall_eq 0 fun x => ?_
  have h1 : E.push q (𝟙 _) x = E.push q f x := by rw [push, push, E.homotopy q hf]
  rw [← E.push_id q x, h1, E.push_eq_zero_of_mem q f h]

/-- For the horn the connecting homomorphism is an isomorphism. -/
theorem bijective_simplexBd_horn :
    Function.Bijective (E.simplexBd q S (n := n) {0}ᶜ) := by
  have h : (simplexPair S (simplexHorn n)).sub ⊆ (simplexPair S (simplexBoundary (n + 1))).sub :=
    fun _ hx => hx.imp_right fun h => simplexFaces_subset _ h
  have hB := simplexPair_smul_mem S (simplexBoundary (n + 1))
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨y, rfl⟩ := (E.exact_triple_right q (simplexPair S (simplexHorn n)) hB h x).1 hx
    have := E.subsingleton_simplexHorn (q + 1) S n
    exact (congrArg _ (Subsingleton.elim y 0)).trans (map_zero _)
  · intro y
    obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, (sub_add_cancel q 1).symm⟩
    have := E.subsingleton_simplexHorn (r + 1) S n
    exact (E.exact_triple_left r (simplexPair S (simplexHorn n)) hB h y).1 (Subsingleton.elim _ _)

variable [DiscreteTopology S.carrier]

theorem bijective_facePairMap {s t : Set (Fin (n + 2))} {j : Fin (n + 2)} (hj : j ∉ s)
    (ht : t = insert j s) :
    Function.Bijective (E.push q (facePairMap S s t j (ht ▸ mem_insert j s))) :=
  E.excisiveMaps.facePairMap S hj ht q

/-- **The suspension isomorphism** `E_q(S × (Δⁿ, ∂Δⁿ)) ≅ E_{q+1}(S × (Δⁿ⁺¹, ∂Δⁿ⁺¹))`: the
connecting homomorphism of the triple `(Δⁿ⁺¹, ∂Δⁿ⁺¹, Λ₀)` maps the image of `m` to its image under
the face `d⁰`. -/
def simplexSusp : (E.h q).obj (simplexPair S (simplexBoundary n)) ≃+
    (E.h (q + 1)).obj (simplexPair S (simplexBoundary (n + 1))) :=
  (AddEquiv.ofBijective _ (E.bijective_facePairMap q S (s := {0}ᶜ) (t := univ) (j := 0)
    (fun h => h rfl) (by ext j; simp [em]))).trans
      (AddEquiv.ofBijective _ (E.bijective_simplexBd_horn q S)).symm

theorem simplexBd_horn_susp (m : (E.h q).obj (simplexPair S (simplexBoundary n))) :
    E.simplexBd q S {0}ᶜ (E.simplexSusp q S m) =
      E.push q (facePairMap S {0}ᶜ univ 0 trivial) m :=
  AddEquiv.apply_symm_apply (AddEquiv.ofBijective _ (E.bijective_simplexBd_horn q S)) _

/-- The groups of `S × (F_s, F_∅)` are generated by the images of the faces. -/
theorem mem_closure_faces (s : Finset (Fin (n + 2))) (y : (E.h q).obj (facesPair S ∅ s)) :
    y ∈ AddSubgroup.closure
      {z | ∃ (j : Fin (n + 2)) (hj : j ∈ (s : Set (Fin (n + 2)))) (v : _),
        z = E.push q (facePairMap S ∅ s j hj) v} := by
  classical
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, (sub_add_cancel q 1).symm⟩
  induction s using Finset.induction_on with
  | empty =>
    have := E.subsingleton_h_of_sub_eq_univ (r + 1)
      (P := facesPair S ∅ ((∅ : Finset (Fin (n + 2))) : Set (Fin (n + 2))))
      (eq_univ_of_forall fun x => x.2.imp_right fun h =>
        simplexFaces_mono Finset.coe_empty.subset h)
    rw [Subsingleton.elim y 0]
    exact zero_mem _
  | insert j s hj ih =>
    have hs : (s : Set (Fin (n + 2))) ⊆ (insert j s : Finset (Fin (n + 2))) :=
      Finset.coe_subset.2 (Finset.subset_insert j s)
    have hjs : j ∈ ((insert j s : Finset (Fin (n + 2))) : Set (Fin (n + 2))) :=
      Finset.mem_insert_self j s
    have hex := E.exact_inner r (simplexPair S (simplexFaces (∅ : Set (Fin (n + 2)))))
      (simplexPair_smul_mem S (simplexFaces (s : Set (Fin (n + 2)))))
      (simplexPair_smul_mem S (simplexFaces ((insert j s : Finset (Fin (n + 2))) : Set _)))
      (fun x hx => hx.imp_right fun h => simplexFaces_mono (empty_subset _) h)
      (fun x hx => hx.imp_right fun h => simplexFaces_mono hs h)
    set ι := innerMap (𝟙 (simplexPair S (simplexFaces (∅ : Set (Fin (n + 2)))))) _ _ _
    set τ := innerMap ((simplexPair S (simplexFaces (∅ : Set (Fin (n + 2))))).toReplaceSub _ _ _)
      _ _ _
    obtain ⟨v, hv⟩ := (E.bijective_facePairMap (r + 1) S (s := (s : Set (Fin (n + 2))))
      (t := (insert j s : Finset (Fin (n + 2)))) (j := j) hj (Finset.coe_insert j s)).2
        (E.push (r + 1) τ y)
    obtain ⟨z, hz⟩ := (hex (y - E.push (r + 1) (facePairMap S ∅ _ j hjs) v)).1 (by
      rw [map_sub, sub_eq_zero, push_push]
      exact hv.symm)
    have h2 : ∀ z' ∈ AddSubgroup.closure
        {z | ∃ (j : Fin (n + 2)) (hj : j ∈ (s : Set (Fin (n + 2)))) (v : _),
          z = E.push (r + 1) (facePairMap S ∅ s j hj) v}, E.push (r + 1) ι z' ∈
        AddSubgroup.closure
          {z | ∃ (i : Fin (n + 2)) (hi : i ∈ ((insert j s : Finset (Fin (n + 2))) : Set _)) (v : _),
            z = E.push (r + 1) (facePairMap S ∅ _ i hi) v} := by
      intro z' hz'
      refine (AddSubgroup.closure_le (K := (AddSubgroup.closure _).comap (E.push (r + 1) ι))).2 ?_
        hz'
      rintro _ ⟨i, hi, v, rfl⟩
      exact AddSubgroup.subset_closure ⟨i, hs hi, v, E.push_push ..⟩
    rw [← sub_add_cancel y (E.push (r + 1) (facePairMap S ∅ _ j hjs) v), ← hz]
    exact add_mem (h2 _ (ih _)) (AddSubgroup.subset_closure ⟨j, hjs, v, rfl⟩)

theorem exists_eq_sum_faces (y : (E.h q).obj (facesPair S (n := n + 1) ∅ univ)) :
    ∃ v : Fin (n + 2) → (E.h q).obj (simplexPair S (simplexBoundary n)),
      y = ∑ j, E.push q (facePairMap S ∅ univ j trivial) (v j) := by
  classical
  have key : ∀ (s : Set (Fin (n + 2))) (hs : s = univ) (y : (E.h q).obj (facesPair S ∅ s)),
      y ∈ AddSubgroup.closure {z | ∃ (j : Fin (n + 2)) (hj : j ∈ s) (v : _),
        z = E.push q (facePairMap S ∅ s j hj) v} := by
    intro s hs y
    obtain rfl : s = ((Finset.univ : Finset (Fin (n + 2))) : Set (Fin (n + 2))) :=
      hs.trans Finset.coe_univ.symm
    exact E.mem_closure_faces q S _ y
  refine AddSubgroup.closure_induction (p := fun y _ => ∃ v : Fin (n + 2) → _,
    y = ∑ j, E.push q (facePairMap S ∅ univ j trivial) (v j)) ?_ ?_ ?_ ?_ (key univ rfl y)
  · rintro _ ⟨j, _, v, rfl⟩
    refine ⟨Pi.single j v, ?_⟩
    rw [Finset.sum_eq_single j (fun i _ hi => by rw [Pi.single_eq_of_ne hi, map_zero])
      fun h => absurd (Finset.mem_univ j) h, Pi.single_eq_same]
  · exact ⟨0, by simp⟩
  · rintro _ _ - - ⟨v, rfl⟩ ⟨v', rfl⟩
    exact ⟨v + v', by simp [Finset.sum_add_distrib]⟩
  · rintro _ - ⟨v, rfl⟩
    exact ⟨-v, by simp⟩

omit [DiscreteTopology S.carrier] in
/-- The degeneracies annihilate the image of the connecting homomorphism. -/
theorem push_simplexCollapse_simplexBd (i : Fin (n + 1))
    (x : (E.h (q + 1)).obj (simplexPair S (simplexBoundary (n + 1)))) :
    E.push q (simplexCollapse S i) (E.simplexBd q S ∅ x) = 0 := by
  let T := (simplexPair S (simplexBoundary n)).replaceSub univ fun _ _ _ => trivial
  let σ : simplexPair S (simplexBoundary (n + 1)) ⟶ T :=
    ⟨⟨fun x => (x.1, x.2.map i.predAbove), TrivialProd.continuous_mk TrivialProd.continuous_fst
      ((StdSimplex.continuous_map ℝ _).comp TrivialProd.continuous_snd)⟩, fun _ _ => rfl,
      fun _ => trivial⟩
  let ρ : (absSub G).obj T ⟶ simplexPair S (simplexBoundary n) :=
    ⟨⟨Subtype.val, continuous_subtype_val⟩, fun _ _ => rfl, fun h => h.elim⟩
  have h : E.push q (simplexCollapse S i) (E.simplexBd q S ∅ x) =
      E.push q ρ (E.push q ((absSub G).map σ) (E.bd q _ x)) := by
    have e : (simplexPair S (simplexFaces ∅)).tripleSub _ (simplexPair_smul_mem S
        (simplexBoundary (n + 1))) ≫ simplexCollapse S i = (absSub G).map σ ≫ ρ := rfl
    exact (E.push_push ..).trans ((congrArg (fun f => E.push q f _) e).trans
      (E.push_push q ((absSub G).map σ) ρ _).symm)
  have := E.subsingleton_h_of_sub_eq_univ (q + 1) (P := T) rfl
  rw [h, ← bd_push, Subsingleton.elim (E.push (q + 1) σ x) 0, map_zero, map_zero]

/-- **The boundary formula.** The connecting homomorphism of `(Δⁿ⁺¹, ∂Δⁿ⁺¹, F_∅)` maps the
suspension of `m` to the alternating sum of the images of `m` under the faces. -/
theorem simplexBd_simplexSusp (m : (E.h q).obj (simplexPair S (simplexBoundary n))) :
    E.simplexBd q S ∅ (E.simplexSusp q S m) =
      ∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) • E.push q (facePairMap S ∅ univ j trivial) m := by
  obtain ⟨v, hv⟩ := E.exists_eq_sum_faces q S (E.simplexBd q S ∅ (E.simplexSusp q S m))
  have h0 : v 0 = m := by
    refine (E.bijective_facePairMap q S (s := {0}ᶜ) (t := univ) (j := 0)
      (fun h => h rfl) (by ext j; simp [em])).1 ?_
    let ι : facesPair S ∅ univ ⟶ facesPair S (n := n + 1) {0}ᶜ univ :=
      innerMap (simplexPairMap (𝟙 S) (.id _) (simplexFaces_mono (empty_subset _)))
        _ _ fun _ hx => hx
    have h1 : E.push q ι (E.simplexBd q S ∅ (E.simplexSusp q S m)) =
        E.simplexBd q S {0}ᶜ (E.simplexSusp q S m) := by
      refine (E.tripleBd_push q _ _ _ _ _).trans (congrArg _ ?_)
      exact E.push_id (q + 1) _
    rw [simplexBd_horn_susp, hv, map_sum, Finset.sum_eq_single 0 (fun j _ hj => ?_)
      fun h => absurd (Finset.mem_univ _) h, push_push] at h1
    · exact h1
    · rw [push_push]
      exact E.push_eq_zero_of_mem q (facePairMap S ∅ univ j trivial ≫ ι)
        (fun x => Or.inr (facePairMap_mem hj x.2)) _
  have h1 (i : Fin (n + 1)) : v i.castSucc + v i.succ = 0 := by
    have h := E.push_simplexCollapse_simplexBd q S i (E.simplexSusp q S m)
    rw [hv, map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i.castSucc),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.2
        ⟨(Fin.castSucc_lt_succ (i := i)).ne', Finset.mem_univ i.succ⟩),
      Finset.sum_eq_zero (fun j hj => ?_), add_zero, push_push, push_push,
      facePairMap_collapse_castSucc, facePairMap_collapse_succ, push_id, push_id] at h
    · exact h
    · rw [Finset.mem_erase, Finset.mem_erase] at hj
      rw [push_push]
      exact E.push_eq_zero_of_mem q _ (facePairMap_collapse_mem S hj.2.1 hj.1) _
  have h2 : ∀ j, v j = (-1 : ℤ) ^ (j : ℕ) • m := by
    intro j
    induction j using Fin.induction with
    | zero => rw [h0, Fin.val_zero, pow_zero, one_smul]
    | succ i ih =>
      rw [eq_neg_of_add_eq_zero_right (h1 i), ih, Fin.val_succ, Fin.val_castSucc, pow_succ,
        mul_neg_one]
      exact (neg_zsmul _ _).symm
  rw [hv]
  exact Finset.sum_congr rfl fun j _ => by rw [h2, map_zsmul]

/-- **The fundamental classes of the simplices**: `E_q(S) ≅ E_{q+n}(S × (Δⁿ, ∂Δⁿ))`. -/
def simplexClass : ∀ n : ℕ, (E.h q).obj S ≃+
    (E.h (simplexDegree q n)).obj (simplexPair S (simplexBoundary n))
  | 0 => { E.push q (simplexZeroIso S).hom with
      invFun := E.push q (simplexZeroIso S).inv
      left_inv := E.push_inv_hom q (simplexZeroIso S)
      right_inv := E.push_hom_inv q (simplexZeroIso S) }
  | n + 1 => (simplexClass n).trans (E.simplexSusp (simplexDegree q n) S)

variable {S} {T : GSpacePair G} [DiscreteTopology T.carrier]

/-- The suspension isomorphisms are natural. -/
theorem push_simplexSusp (f : S ⟶ T) (m : (E.h q).obj (simplexPair S (simplexBoundary n))) :
    E.push (q + 1) (simplexPairMap f (.id _) (mapsTo_id _)) (E.simplexSusp q S m) =
      E.simplexSusp q T (E.push q (simplexPairMap f (.id _) (mapsTo_id _)) m) := by
  refine (E.bijective_simplexBd_horn q T).1 ?_
  rw [simplexBd_horn_susp, push_push]
  refine (E.tripleBd_push q (simplexPairMap f (.id _) (mapsTo_id (simplexFaces {0}ᶜ)))
    (simplexPair_smul_mem S (simplexBoundary (n + 1)))
    (simplexPair_smul_mem T (simplexBoundary (n + 1)))
      (fun x hx => hx.imp_left fun h => f.mapsTo h) (E.simplexSusp q S m)).symm.trans ?_
  refine (congrArg _ (E.simplexBd_horn_susp q S m)).trans ?_
  refine (E.push_push q (facePairMap S {0}ᶜ univ 0 trivial) _ m).trans ?_
  rfl

/-- The fundamental classes of the simplices are natural. -/
theorem push_simplexClass (f : S ⟶ T) (n : ℕ) (m : (E.h q).obj S) :
    E.push _ (simplexPairMap f (.id _) (mapsTo_id _)) (E.simplexClass q S n m) =
      E.simplexClass q T n (E.push q f m) := by
  induction n with
  | zero => exact (E.push_push ..).trans (E.push_push q f (simplexZeroIso T).hom m).symm
  | succ n ih => exact (E.push_simplexSusp _ f _).trans (congrArg _ ih)

variable (S) in
/-- If `E_q(S) = 0` for `q ≠ 0`, then `E_q(S × (Δⁿ, ∂Δⁿ)) = 0` for `q ≠ n`. -/
theorem subsingleton_simplexPair (hS : ∀ q, q ≠ 0 → Subsingleton ((E.h q).obj S)) (n : ℕ)
    (hq : q ≠ simplexDegree 0 n) :
    Subsingleton ((E.h q).obj (simplexPair S (simplexBoundary n))) := by
  obtain ⟨r, rfl⟩ : ∃ r, q = simplexDegree r n :=
    ⟨q - n, by rw [simplexDegree_eq, sub_add_cancel]⟩
  have := hS r fun h => hq (h ▸ rfl)
  exact (E.simplexClass r S n).symm.toEquiv.subsingleton

end Simplex

variable {E} {E' : EquivariantHomologyTheory.{u, w'} G} (φ : Transformation E E')
  (S : GSpacePair G) [DiscreteTopology S.carrier]

/-- The suspension isomorphisms are compatible with transformations of theories. -/
theorem Transformation.app_simplexSusp {n : ℕ}
    (m : (E.h q).obj (simplexPair S (simplexBoundary n))) :
    φ.app (q + 1) _ (E.simplexSusp q S m) = E'.simplexSusp q S (φ.app q _ m) := by
  refine (E'.bijective_simplexBd_horn q S).1 ?_
  rw [simplexBd_horn_susp]
  refine (DFunLike.congr_fun (φ.app_tripleBd q (simplexPair S (simplexFaces {0}ᶜ)) _
    (simplexPair_smul_mem S (simplexBoundary (n + 1)))) (E.simplexSusp q S m)).symm.trans ?_
  exact (congrArg _ (E.simplexBd_horn_susp q S m)).trans (φ.naturality q _ m)

/-- The fundamental classes are compatible with transformations of theories. -/
theorem Transformation.app_simplexClass (n : ℕ) (m : (E.h q).obj S) :
    φ.app _ _ (E.simplexClass q S n m) = E'.simplexClass q S n (φ.app q S m) := by
  induction n with
  | zero => exact φ.naturality q _ m
  | succ n ih => exact (φ.app_simplexSusp _ S _).trans (congrArg _ ih)

end EquivariantHomologyTheory

end TopComb
