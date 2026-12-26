module

public import PaperLib.Order.Interval.ShellablePoset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max

/-!
# Extensions of shellings and cones over principal ideals of posets

`ShellingExtends n K L` says that the complex `L` arises from the complex `K` by attaching finitely
many simplices with `n` vertices one after the other as in a shelling: each of them meets the
complex constructed before it in a union of facets of its boundary. For `K = ⊥` this is
shellability of dimension `n - 1` (`ShellingExtends.isShellable`).

The relation is transitive, and it can be used for recursive constructions of shellings: if a cone
is attached to `K` along `A`, and the base `C` of the cone has a shelling that begins with a
shelling of `A`, then the shelling extends over the cone (`ShellingExtends.cone`). For order
complexes this gives the step of the recursive coatom orderings of Björner and Wachs
(`ShellingExtends.chainComplex_union_Iic`): if `Q` is a lower set of a poset and `a ∉ Q`, and the
order complex of `{x | x < a}` has a shelling that begins with the part contained in `Q`, then the
shelling extends from the order complex of `Q` to that of `Q ∪ {x | x ≤ a}`.

## Main definitions

* `ShellingExtends n K L`.
* `chainComplex S`: the complex of the nonempty finite chains contained in a subset `S` of a poset.

## References

* A. Björner, M. Wachs, *On lexicographically shellable posets*, Trans. Amer. Math. Soc. 277 (1983),
  323–341.
-/

@[expose] public section

open PreAbstractSimplicialComplex

namespace TopComb

variable {ι : Type*} {n : ℕ} {K L A C : PreAbstractSimplicialComplex ι}

/-- `L` arises from `K` by attaching finitely many simplices with `n` vertices, each of which meets
the complex constructed before in a union of facets of its boundary: every face `σ` of this complex
misses a vertex `v` of the attached simplex `F` such that the face of `F` opposite to `v` belongs to
the complex. -/
inductive ShellingExtends (n : ℕ) (K : PreAbstractSimplicialComplex ι) :
    PreAbstractSimplicialComplex ι → Prop
  | refl : ShellingExtends n K K
  | step {L L' : PreAbstractSimplicialComplex ι} {F : Finset ι} (h : ShellingExtends n K L)
      (hF : F.card = n) (hL : ∀ σ, σ ∈ L' ↔ σ ∈ L ∨ σ.Nonempty ∧ σ ⊆ F)
      (hv : ∀ σ ∈ L, ∃ v ∈ F, v ∉ σ ∧ ∀ τ ⊆ F, v ∉ τ → τ.Nonempty → τ ∈ L) :
      ShellingExtends n K L'

namespace ShellingExtends

theorem trans (h : ShellingExtends n K L) (h' : ShellingExtends n L C) : ShellingExtends n K C := by
  induction h' with
  | refl => exact h
  | step _ hF hL hv ih => exact ih.step hF hL hv

theorem le (h : ShellingExtends n K L) : K ≤ L := by
  induction h with
  | refl => exact le_rfl
  | step _ _ hL _ ih => exact fun σ hσ => (hL σ).mpr (Or.inl (ih hσ))

/-- A complex with a shelling extended from a shellable complex is shellable. -/
theorem isShellable_of_isShellable {d : ℕ} (h : ShellingExtends (d + 1) K L)
    (hK : K.IsShellable d) : L.IsShellable d := by
  classical
  induction h with
  | refl => exact hK
  | @step L L' F _ hF hL hv ih =>
    obtain ⟨m, G, hG, rfl⟩ := isShellable_iff.mp ih
    have hG' := isShellingOrder_iff_finset.mp hG
    refine isShellable_iff.mpr ⟨m + 1, Fin.snoc G F, isShellingOrder_iff_finset.mpr ⟨?_, ?_⟩, ?_⟩
    · intro j
      induction j using Fin.lastCases with
      | last => rwa [Fin.snoc_last]
      | cast j => rw [Fin.snoc_castSucc]; exact hG'.1 j
    · intro i j hij
      induction j using Fin.lastCases with
      | cast j =>
        obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr (hij.trans (Fin.castSucc_lt_last j)).ne
        obtain ⟨k, x, hk, hx, h1, h2⟩ := hG'.2 i j (Fin.castSucc_lt_castSucc_iff.mp hij)
        refine ⟨k.castSucc, x, Fin.castSucc_lt_castSucc_iff.mpr hk, ?_⟩
        simp only [Fin.snoc_castSucc]
        exact ⟨hx, h1, h2⟩
      | last =>
        obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr hij.ne
        have hmem : ∀ k : Fin m, G k ∈ ofFacets G := fun k => mem_ofFacets_iff.mpr
          ⟨Finset.card_pos.mp (by rw [hG'.1 k]; omega), k, Finset.Subset.refl _⟩
        obtain ⟨v, hvF, hvi, h1⟩ := hv _ (hmem i)
        -- the facet of `F` opposite to `v` is contained in an earlier facet
        obtain ⟨k, hk, hki⟩ : ∃ k : Fin m, F.erase v ⊆ G k ∧ (F.erase v = ∅ → k = i) := by
          by_cases h0 : F.erase v = ∅
          · exact ⟨i, h0 ▸ Finset.empty_subset _, fun _ => rfl⟩
          · obtain ⟨-, k, hk⟩ := mem_ofFacets_iff.mp (h1 _ (Finset.erase_subset v F)
              (Finset.notMem_erase v F) (Finset.nonempty_iff_ne_empty.mpr h0))
            exact ⟨k, hk, fun h => absurd h h0⟩
        have hvk : v ∉ G k := by
          intro hvk
          have h2 : F ⊆ G k := fun x hx => by
            by_cases hxv : x = v
            · exact hxv ▸ hvk
            · exact hk (Finset.mem_erase.mpr ⟨hxv, hx⟩)
          have h3 : F = G k := Finset.eq_of_subset_of_card_le h2 (by rw [hG'.1 k, hF])
          obtain ⟨w, hw, hwk, -⟩ := hv _ (hmem k)
          exact hwk (h3 ▸ hw)
        have h2 : G k ∩ F = F.erase v := by
          ext x
          rw [Finset.mem_inter, Finset.mem_erase]
          exact ⟨fun h => ⟨fun hxv => hvk (hxv ▸ h.1), h.2⟩,
            fun h => ⟨hk (Finset.mem_erase.mpr h), h.2⟩⟩
        refine ⟨k.castSucc, v, Fin.castSucc_lt_last k, ?_⟩
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        refine ⟨hvF, ?_, h2⟩
        rw [h2]
        intro x hx
        rw [Finset.mem_inter] at hx
        exact Finset.mem_erase.mpr ⟨fun h => hvi (h ▸ hx.1), hx.2⟩
    · refine SetLike.ext fun σ => ?_
      rw [hL, mem_ofFacets_iff, mem_ofFacets_iff, Fin.exists_fin_succ', ← and_or_left]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]

/-- A shelling extended from the void complex is a shelling. -/
theorem isShellable {d : ℕ} (h : ShellingExtends (d + 1) ⊥ L) : L.IsShellable d := by
  classical
  exact h.isShellable_of_isShellable (isShellable_iff.mpr ⟨0, Fin.elim0,
    isShellingOrder_iff_finset.mpr ⟨fun j => j.elim0, fun _ j => j.elim0⟩, (ofFacets_zero _).symm⟩)

end ShellingExtends

/-! ### Cones -/

/-- The faces of the cone with apex `a` over `L`: the nonempty sets contained in `{a} ∪ τ` for a
face `τ` of `L`. The cone over the void complex is void. -/
def coneOverComplex (a : ι) (L : PreAbstractSimplicialComplex ι) :
    PreAbstractSimplicialComplex ι where
  faces := {σ | σ.Nonempty ∧ ∃ τ ∈ L, ∀ x ∈ σ, x = a ∨ x ∈ τ}
  isRelLowerSet_faces := fun _ ⟨hσ, τ, hτ, h⟩ =>
    ⟨hσ, fun _ hs hne => ⟨hne, τ, hτ, fun x hx => h x (hs hx)⟩⟩

theorem mem_coneOverComplex {a : ι} {σ : Finset ι} :
    σ ∈ coneOverComplex a L ↔ σ.Nonempty ∧ ∃ τ ∈ L, ∀ x ∈ σ, x = a ∨ x ∈ τ := Iff.rfl

private theorem mem_of_subset {σ τ : Finset ι} (h : σ ∈ L) (hτ : τ ⊆ σ) (hne : τ.Nonempty) :
    τ ∈ L := (L.isRelLowerSet_faces h).2 hτ hne

private theorem nonempty_of_mem {σ : Finset ι} (h : σ ∈ L) : σ.Nonempty :=
  (L.isRelLowerSet_faces h).1

/-- **Shellings and cones.** Let the cone over `C` be attached to `K` along `A = K ∩ C`. If `C` has
a shelling that begins with a shelling of `A`, then every shelling of `K` extends over the cone.
Here `A` is not void unless `K` is, and `C` has facets with at least one vertex. -/
theorem ShellingExtends.cone {a : ι} (hA : ShellingExtends n ⊥ A) (hC : ShellingExtends n A C)
    (hAK : A ≤ K) (hKC : ∀ σ ∈ K, σ ∈ C → σ ∈ A) (hne : ∀ σ ∈ K, ∃ τ, τ ∈ A)
    (haK : ∀ σ ∈ K, a ∉ σ) (haC : ∀ σ ∈ C, a ∉ σ) :
    ShellingExtends (n + 1) K (K ⊔ coneOverComplex a C) := by
  classical
  have hsup : ∀ {L : PreAbstractSimplicialComplex ι} {σ},
      σ ∈ K ⊔ coneOverComplex a L ↔ σ ∈ K ∨ σ ∈ coneOverComplex a L := Iff.rfl
  -- the attaching condition in one step
  have key : ∀ {L L' : PreAbstractSimplicialComplex ι} {F : Finset ι}, F.card = n → a ∉ F →
      (∀ σ, σ ∈ L' ↔ σ ∈ L ∨ σ.Nonempty ∧ σ ⊆ F) → F.Nonempty →
      (∀ σ ∈ L, ∃ v ∈ F, v ∉ σ ∧ ∀ τ ⊆ F, v ∉ τ → τ.Nonempty → τ ∈ L) →
      (F ∈ K ∨ ∀ σ ∈ K, ∃ τ ∈ L, σ ∩ F ⊆ τ) →
      ShellingExtends (n + 1) K (K ⊔ coneOverComplex a L) →
      ShellingExtends (n + 1) K (K ⊔ coneOverComplex a L') := by
    intro L L' F hF haF hL hFne hv hFK h
    refine h.step (F := insert a F) (by rw [Finset.card_insert_of_notMem haF, hF]) (fun σ => ?_)
      fun σ hσ => ?_
    · rw [hsup, hsup, mem_coneOverComplex, mem_coneOverComplex, or_assoc]
      refine or_congr_right ⟨?_, ?_⟩
      · rintro ⟨hσ, τ, hτ, hστ⟩
        rcases (hL τ).mp hτ with h1 | h1
        · exact Or.inl ⟨hσ, τ, h1, hστ⟩
        · exact Or.inr ⟨hσ, fun x hx => Finset.mem_insert.mpr ((hστ x hx).imp_right (h1.2 ·))⟩
      · rintro (⟨hσ, τ, hτ, hστ⟩ | ⟨hσ, h1⟩)
        · exact ⟨hσ, τ, (hL τ).mpr (Or.inl hτ), hστ⟩
        · exact ⟨hσ, F, (hL F).mpr (Or.inr ⟨hFne, Finset.Subset.refl F⟩),
            fun x hx => Finset.mem_insert.mp (h1 hx)⟩
    · -- a face `τ₀` of `L` that contains the intersection with `F` gives the vertex
      have hstep : ∀ τ₀ ∈ L, (∀ v ∈ F, v ∈ σ → v ∈ τ₀) → ∃ v ∈ insert a F, v ∉ σ ∧
          ∀ τ ⊆ insert a F, v ∉ τ → τ.Nonempty → τ ∈ K ⊔ coneOverComplex a L := by
        intro τ₀ hτ₀ h1
        obtain ⟨v, hvF, hvτ, h2⟩ := hv τ₀ hτ₀
        refine ⟨v, Finset.mem_insert_of_mem hvF, fun h => hvτ (h1 v hvF h), fun τ hτ hvτ' hτne =>
          hsup.mpr (Or.inr (mem_coneOverComplex.mpr ⟨hτne, ?_⟩))⟩
        by_cases h3 : (τ.erase a).Nonempty
        · refine ⟨τ.erase a, h2 _ (fun x hx => ?_) (fun h => hvτ' (Finset.mem_of_mem_erase h)) h3,
            fun x hx => or_iff_not_imp_left.mpr fun h => Finset.mem_erase.mpr ⟨h, hx⟩⟩
          rw [Finset.mem_erase] at hx
          exact (Finset.mem_insert.mp (hτ hx.2)).resolve_left hx.1
        · exact ⟨τ₀, hτ₀, fun x hx => Or.inl (by_contra fun h =>
            h3 ⟨x, Finset.mem_erase.mpr ⟨h, hx⟩⟩)⟩
      rcases hsup.mp hσ with hσ | hσ
      · rcases hFK with hFK | hFK
        · refine ⟨a, Finset.mem_insert_self _ _, haK σ hσ, fun τ hτ haτ hτne =>
            hsup.mpr (Or.inl (mem_of_subset hFK (fun x hx => ?_) hτne))⟩
          exact (Finset.mem_insert.mp (hτ hx)).resolve_left fun h => haτ (h ▸ hx)
        · obtain ⟨τ₀, hτ₀, h1⟩ := hFK σ hσ
          exact hstep τ₀ hτ₀ fun v hvF hvσ => h1 (Finset.mem_inter.mpr ⟨hvσ, hvF⟩)
      · obtain ⟨-, τ₀, hτ₀, h1⟩ := mem_coneOverComplex.mp hσ
        exact hstep τ₀ hτ₀ fun v hvF hvσ => (h1 v hvσ).resolve_left fun h => haF (h ▸ hvF)
  -- a simplex without vertices changes nothing
  have hempty : ∀ {L L' : PreAbstractSimplicialComplex ι} {F : Finset ι},
      (∀ σ, σ ∈ L' ↔ σ ∈ L ∨ σ.Nonempty ∧ σ ⊆ F) → ¬F.Nonempty → L' = L := fun hL hF =>
    SetLike.ext fun σ => (hL σ).trans (or_iff_left fun h => hF (h.1.mono h.2))
  have h1 : ∀ {L}, ShellingExtends n ⊥ L → L ≤ A →
      ShellingExtends (n + 1) K (K ⊔ coneOverComplex a L) := by
    intro L hL
    induction hL with
    | refl =>
      intro _
      have h0 : K ⊔ coneOverComplex a ⊥ = K := SetLike.ext fun σ =>
        hsup.trans (or_iff_left fun ⟨_, _, h, _⟩ => h.elim)
      rw [h0]
      exact .refl
    | @step L L' F _ hF hL hv ih =>
      intro hLA
      by_cases hFne : F.Nonempty
      · have hFL : F ∈ L' := (hL F).mpr (Or.inr ⟨hFne, Finset.Subset.refl F⟩)
        exact key hF (haC F (hC.le (hLA hFL))) hL hFne hv (Or.inl (hAK (hLA hFL)))
          (ih fun σ hσ => hLA ((hL σ).mpr (Or.inl hσ)))
      · rw [hempty hL hFne] at hLA ⊢
        exact ih hLA
  have h2 : ∀ {L}, ShellingExtends n A L → L ≤ C →
      ShellingExtends (n + 1) K (K ⊔ coneOverComplex a L) := by
    intro L hL
    induction hL with
    | refl => exact fun _ => h1 hA le_rfl
    | @step L L' F hAL hF hL hv ih =>
      intro hLC
      by_cases hFne : F.Nonempty
      · have hFL : F ∈ C := hLC ((hL F).mpr (Or.inr ⟨hFne, Finset.Subset.refl F⟩))
        refine key hF (haC F hFL) hL hFne hv (Or.inr fun σ hσ => ?_)
          (ih fun σ hσ => hLC ((hL σ).mpr (Or.inl hσ)))
        by_cases h0 : (σ ∩ F).Nonempty
        · exact ⟨σ ∩ F, hAL.le (hKC _ (mem_of_subset hσ Finset.inter_subset_left h0)
            (mem_of_subset hFL Finset.inter_subset_right h0)), Finset.Subset.refl _⟩
        · obtain ⟨τ, hτ⟩ := hne σ hσ
          exact ⟨τ, hAL.le hτ, by rw [Finset.not_nonempty_iff_eq_empty.mp h0]; simp⟩
      · rw [hempty hL hFne] at hLC ⊢
        exact ih hLC
  exact h2 hC le_rfl

/-! ### Order complexes of lower sets -/

section Poset

variable {P : Type*} [PartialOrder P]

/-- The complex of the nonempty finite chains that are contained in a subset `S` of a poset, with
the elements of the whole poset as possible vertices. This is the full subcomplex
`TopComb.Nerve.fullSub` of the order complex on the set `S`. -/
def chainComplex (S : Set P) : PreAbstractSimplicialComplex P where
  faces := {σ | σ.Nonempty ∧ IsChain (· ≤ ·) (σ : Set P) ∧ ↑σ ⊆ S}
  isRelLowerSet_faces := fun _ ⟨hσ, h1, h2⟩ => ⟨hσ, fun _ hs hne =>
    ⟨hne, h1.mono (Finset.coe_subset.mpr hs), (Finset.coe_subset.mpr hs).trans h2⟩⟩

theorem mem_chainComplex {S : Set P} {σ : Finset P} :
    σ ∈ chainComplex S ↔ σ.Nonempty ∧ IsChain (· ≤ ·) (σ : Set P) ∧ ↑σ ⊆ S := Iff.rfl

theorem chainComplex_empty : chainComplex (∅ : Set P) = ⊥ := by
  refine SetLike.ext fun σ => iff_of_false (fun h => ?_) id
  obtain ⟨⟨x, hx⟩, -, h⟩ := mem_chainComplex.mp h
  exact h hx

theorem chainComplex_mono {S T : Set P} (h : S ⊆ T) : chainComplex S ≤ chainComplex T :=
  fun _ hσ => ⟨hσ.1, hσ.2.1, hσ.2.2.trans h⟩

/-- The complex of the chains in the image of a set under an order embedding. -/
theorem map_chainComplex {Q : Type*} [PartialOrder Q] [DecidableEq Q] (f : P ↪o Q) (S : Set P) :
    (chainComplex S).map f = chainComplex (f '' S) := by
  classical
  refine SetLike.ext fun σ => mem_map_iff.trans ⟨?_, fun ⟨h1, h2, h3⟩ => ?_⟩
  · rintro ⟨τ, ⟨h1, h2, h3⟩, rfl⟩
    refine ⟨h1.image f, ?_, by simpa using Set.image_mono h3⟩
    rw [Finset.coe_image]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ -
    exact (h2.total hx hy).imp f.le_iff_le.mpr f.le_iff_le.mpr
  · have h4 : (σ.preimage f f.injective.injOn).image f = σ := by
      rw [Finset.image_preimage, Finset.filter_eq_self]
      exact fun x hx => Set.image_subset_range f S (h3 hx)
    refine ⟨σ.preimage f f.injective.injOn, ⟨?_, fun x hx y hy _ => ?_, fun x hx => ?_⟩, h4⟩
    · rw [← h4] at h1
      exact Finset.image_nonempty.mp h1
    · exact (h2.total (Finset.mem_preimage.mp hx) (Finset.mem_preimage.mp hy)).imp
        f.le_iff_le.mp f.le_iff_le.mp
    · obtain ⟨y, hy, h⟩ := h3 (Finset.mem_preimage.mp hx)
      exact f.injective h ▸ hy

/-- `chainComplex S` is the order complex of `S` with other names for the vertices. -/
theorem map_orderComplex_subtype [DecidableEq P] (S : Set P) :
    (TauCeti.AbstractSimplicialComplex.orderComplex S).toPreAbstractSimplicialComplex.map
      Subtype.val = chainComplex S := SetLike.ext fun σ => by
  rw [Order.mem_map_orderComplex_subtype_iff,
    TauCeti.AbstractSimplicialComplex.mem_orderComplex_iff, mem_chainComplex, and_assoc]

/-- Shellability of `chainComplex S` is shellability of the order complex of `S`. -/
theorem isShellable_chainComplex_iff {S : Set P} {d : ℕ} : (chainComplex S).IsShellable d ↔
    (TauCeti.AbstractSimplicialComplex.orderComplex S).IsShellable d := by
  classical
  rw [← map_orderComplex_subtype, isShellable_map_iff Subtype.val_injective]
  exact (AbstractSimplicialComplex.isShellable_def _ d).symm

/-- **The step of a recursive coatom ordering.** Let `Q` be a lower set of a poset, let `a ∉ Q`, and
let `{x | x < a}` be nonempty and meet `Q` unless `Q` is empty. If the order complex of
`{x | x < a}` has a shelling that begins with a shelling of the part contained in `Q`, then every
shelling of the order complex of `Q` extends to `Q ∪ {x | x ≤ a}`. -/
theorem ShellingExtends.chainComplex_union_Iic {Q : Set P} {a : P} (hQ : IsLowerSet Q) (ha : a ∉ Q)
    (hA : ShellingExtends n ⊥ (chainComplex (Q ∩ Set.Iio a)))
    (hC : ShellingExtends n (chainComplex (Q ∩ Set.Iio a)) (chainComplex (Set.Iio a)))
    (hne : (Set.Iio a).Nonempty) (hQne : Q.Nonempty → (Q ∩ Set.Iio a).Nonempty) :
    ShellingExtends (n + 1) (chainComplex Q) (chainComplex (Q ∪ Set.Iic a)) := by
  classical
  have h := ShellingExtends.cone (K := chainComplex Q) (a := a) hA hC
    (fun σ hσ => ⟨hσ.1, hσ.2.1, hσ.2.2.trans Set.inter_subset_left⟩)
    (fun σ hσ hσ' => ⟨hσ.1, hσ.2.1, Set.subset_inter hσ.2.2 hσ'.2.2⟩)
    (fun σ hσ => by
      obtain ⟨x, hx⟩ := hσ.1
      obtain ⟨y, hy⟩ := hQne ⟨x, hσ.2.2 hx⟩
      exact ⟨{y}, by simp, by simp, by simpa using hy⟩)
    (fun σ hσ h => ha (hσ.2.2 h)) fun σ hσ h => lt_irrefl a (hσ.2.2 h)
  convert h using 1
  refine SetLike.ext fun σ => ?_
  constructor
  · rintro ⟨h1, h2, h3⟩
    by_cases haσ : ∃ x ∈ σ, x ∈ Q ∧ ∀ y ∈ σ, y ≤ x
    · obtain ⟨x, -, hx, h4⟩ := haσ
      exact Or.inl ⟨h1, h2, fun y hy => hQ (h4 y hy) hx⟩
    · refine Or.inr ⟨h1, ?_⟩
      -- the greatest element of the chain is not in `Q`, so the chain is below `a`
      obtain ⟨x, hx, hmax⟩ := σ.exists_maximal h1
      have hmax' : ∀ y ∈ σ, y ≤ x := fun y hy => (h2.total hy hx).elim id fun h => hmax hy h
      have h4 : ∀ y ∈ σ, y ≤ a := fun y hy => (hmax' y hy).trans
        ((h3 hx).resolve_left fun h => haσ ⟨x, hx, h, hmax'⟩)
      by_cases h5 : (σ.erase a).Nonempty
      · exact ⟨σ.erase a, ⟨h5, h2.mono (by simp), fun y hy => (h4 y
          (Finset.mem_of_mem_erase hy)).lt_of_ne (Finset.ne_of_mem_erase hy)⟩,
          fun y hy => or_iff_not_imp_left.mpr fun h => Finset.mem_erase.mpr ⟨h, hy⟩⟩
      · obtain ⟨z, hz⟩ := hne
        exact ⟨{z}, ⟨by simp, by simp, by simpa using hz⟩, fun y hy => Or.inl (by_contra fun h =>
          h5 ⟨y, Finset.mem_erase.mpr ⟨h, hy⟩⟩)⟩
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, τ, ⟨-, h2, h3⟩, h4⟩)
    · exact ⟨h1, h2, h3.trans Set.subset_union_left⟩
    · have h5 : ∀ x ∈ σ, x ≤ a := fun x hx => (h4 x hx).elim (fun h => h.le) fun h => (h3 h).le
      refine ⟨h1, fun x hx y hy hxy => ?_, fun x hx => Or.inr (h5 x hx)⟩
      rcases h4 x hx with h | hx'
      · exact Or.inr (h ▸ h5 y hy)
      · rcases h4 y hy with h | hy'
        · exact Or.inl (h ▸ h5 x hx)
        · exact h2 hx' hy' hxy

/-- The step of a recursive coatom ordering for a minimal element `a`: every shelling of dimension
zero extends by a point. -/
theorem ShellingExtends.chainComplex_insert_of_isMin {Q : Set P} {a : P} (hQ : IsLowerSet Q)
    (ha : a ∉ Q) (hmin : IsMin a) (hQmin : ∀ x ∈ Q, ¬x ≤ a) :
    ShellingExtends 1 (chainComplex Q) (chainComplex (Q ∪ Set.Iic a)) := by
  have hIic : Set.Iic a = {a} := Set.eq_singleton_iff_unique_mem.mpr
    ⟨le_rfl, fun x hx => hx.antisymm (hmin hx)⟩
  refine ShellingExtends.refl.step (F := {a}) (Finset.card_singleton a) (fun σ => ?_) fun σ hσ =>
    ⟨a, Finset.mem_singleton_self a, fun h => ha (hσ.2.2 h), fun τ hτ haτ ⟨x, hx⟩ =>
      absurd (Finset.mem_singleton.mp (hτ hx) ▸ hx) haτ⟩
  rw [hIic, mem_chainComplex, mem_chainComplex]
  constructor
  · rintro ⟨h1, h2, h3⟩
    by_cases haσ : a ∈ σ
    · refine Or.inr ⟨h1, fun x hx => Finset.mem_singleton.mpr ?_⟩
      rcases h3 hx with hxQ | hxa
      · by_contra hne
        rcases h2 hx haσ hne with h | h
        · exact hQmin x hxQ h
        · exact ha (hQ h hxQ)
      · exact hxa
    · exact Or.inl ⟨h1, h2, fun x hx => (h3 hx).resolve_right fun h => haσ (h ▸ hx)⟩
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2⟩)
    · exact ⟨h1, h2, h3.trans Set.subset_union_left⟩
    · have h3 : (σ : Set P) ⊆ {a} := fun x hx => Finset.mem_singleton.mp (h2 hx)
      exact ⟨h1, (Set.subsingleton_singleton.anti h3).isChain, h3.trans Set.subset_union_right⟩

end Poset

end TopComb
