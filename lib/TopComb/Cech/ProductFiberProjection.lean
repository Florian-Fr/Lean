module

public import TopComb.Cech.ProductFiberVanishing
public import TopComb.Cech.ProductFiberZero
public import TopComb.Cech.ClosedSubspace
public import TopComb.Cech.Spheres

@[expose] public section

/-!
# The projection `X × Y → X` for a compact acyclic factor `Y`

Let `X` and `Y` be compact Hausdorff spaces with `Y` nonempty and preconnected, and
`Ȟⁱ(Y; M) = 0` for `0 < i < n`. Then `pr₁^* : Ȟⁱ(X; M) → Ȟⁱ(X × Y; M)` is an isomorphism for
`i < n` (`Cech.isIso_cohomologyMap_fst`) and a monomorphism in every degree
(`Cech.mono_cohomologyMap_fst`); likewise for `pr₂ : Y × X → X`
(`Cech.isIso_cohomologyMap_snd`, `Cech.mono_cohomologyMap_snd`).

**Proof.** `Ȟⁱ(Y, {y₀}; M) = 0` for `i < n` (`Cech.subsingleton_cohomology_rel_singleton`), so
`Ȟⁱ(X × Y, X × {y₀}; M) = 0` for `i < n` (`Cech.subsingleton_cohomology_prod`). The section
`x ↦ (x, y₀)` splits `pr₁^*`, and its map is injective in degrees `< n` by the exact sequence of the
closed pair `(X × Y, X × {y₀})`.
-/

noncomputable section

open Set CategoryTheory

namespace TopComb.Cech

universe u v

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {R : Type v} [CommRing R]
  (M : ModuleCat.{max u v} R)

/-- A map `f` with a map `g` such that `g ∘ f = id` induces injective maps in cohomology. -/
theorem injective_cohomologyMap_of_leftInverse {f : X → Y} {g : Y → X} (hf : Continuous f)
    (hg : Continuous g) (hgf : ∀ x, g (f x) = x) (n : ℕ) :
    Function.Injective (cohomologyMap (G := PUnit.{1}) .rel M n hg (fun _ _ => rfl)
      (empty_subset (g ⁻¹' ∅))).hom := by
  have e := cohomologyMap_comp (G := PUnit.{1}) (k := .rel) (A := ∅) (B := ∅) (C := ∅) (M := M)
    (n := n) hf (fun _ _ => rfl) hg (fun _ _ => rfl) (hg.comp hf) (fun _ _ => rfl) (empty_subset _)
    (empty_subset _) (empty_subset _)
  rw [cohomologyMap_eq_id (k := .rel) (M := M) (n := n) (hg.comp hf) _ (funext hgf)] at e
  intro a b hab
  have := congrArg (cohomologyMap (G := PUnit.{1}) .rel M n hf (fun _ _ => rfl)
    (empty_subset _)).hom hab
  rwa [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← e] at this

/-- **`Ȟⁱ(Y, {y₀}; M) = 0`** for `i < n` if `Y` is preconnected and Hausdorff and
`Ȟⁱ(Y; M) = 0` for `0 < i < n`. -/
theorem subsingleton_cohomology_rel_singleton [T2Space Y] [PreconnectedSpace Y] (y₀ : Y) {n : ℕ}
    (hY : ∀ i, 0 < i → i < n → Subsingleton (cohomology PUnit.{1} Y ∅ M i)) {i : ℕ}
    (hi : i < n) : Subsingleton (cohomology PUnit.{1} Y {y₀} M i) := by
  cases i with
  | zero => exact subsingleton_cohomology_zero_of_preconnected (singleton_nonempty y₀) M
  | succ j =>
    have := hY (j + 1) (Nat.succ_pos j) hi
    refine ⟨fun z z' => ?_⟩
    suffices h : ∀ z : cohomology PUnit.{1} Y {y₀} M (j + 1), z = 0 by rw [h z, h z']
    intro z
    have hS : IsClosed ({y₀} : Set Y) := isClosed_singleton
    obtain ⟨w, rfl⟩ := (exact_closedPair₃ {y₀} M j hS z).1 (Subsingleton.elim _ _)
    -- the restriction to `{y₀}` is onto: it is split by the constant map
    let c : Y → ({y₀} : Set Y) := fun _ => ⟨y₀, rfl⟩
    have hc : Continuous c := continuous_const
    have e := cohomologyMap_comp (G := PUnit.{1}) (k := .rel) (A := ∅) (B := ∅) (C := ∅) (M := M)
      (n := j) (continuous_subtype_val (p := (· ∈ ({y₀} : Set Y)))) (fun _ _ => rfl) hc
      (fun _ _ => rfl) (hc.comp continuous_subtype_val) (fun _ _ => rfl) (empty_subset _)
      (empty_subset _) (empty_subset _)
    rw [cohomologyMap_eq_id (k := .rel) (M := M) (n := j) (hc.comp continuous_subtype_val) _
      (funext fun s : ({y₀} : Set Y) => Subtype.ext s.2.symm)] at e
    have hw : w = (cohomologyRestriction {y₀} M j).hom
        ((cohomologyMap (G := PUnit.{1}) .rel M j hc (fun _ _ => rfl)
          (empty_subset _)).hom w) := by
      rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← e]
      rfl
    rw [hw]
    exact (exact_closedPair₂ {y₀} M j hS _).2 ⟨_, rfl⟩

/-- **`pr₁^* : Ȟⁱ(X; M) → Ȟⁱ(X × Y; M)` is injective** for nonempty `Y`. -/
theorem mono_cohomologyMap_fst [Nonempty Y] (i : ℕ) :
    Mono (cohomologyMap (G := PUnit.{1}) .rel M i (continuous_fst (X := X) (Y := Y))
      (fun _ _ => rfl) (empty_subset (Prod.fst ⁻¹' (∅ : Set X)))) := by
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  exact ConcreteCategory.mono_of_injective _ (injective_cohomologyMap_of_leftInverse.{u, v} M
    (f := fun x => (x, y₀)) (continuous_id.prodMk continuous_const) continuous_fst
    (fun _ => rfl) i)

/-- **`pr₂^* : Ȟⁱ(X; M) → Ȟⁱ(Y × X; M)` is injective** for nonempty `Y`. -/
theorem mono_cohomologyMap_snd [Nonempty Y] (i : ℕ) :
    Mono (cohomologyMap (G := PUnit.{1}) .rel M i (continuous_snd (X := Y) (Y := X))
      (fun _ _ => rfl) (empty_subset (Prod.snd ⁻¹' (∅ : Set X)))) := by
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  exact ConcreteCategory.mono_of_injective _ (injective_cohomologyMap_of_leftInverse.{u, v} M
    (f := fun x => (y₀, x)) (continuous_const.prodMk continuous_id) continuous_snd
    (fun _ => rfl) i)

variable [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]

/-- **`pr₁^* : Ȟⁱ(X; M) → Ȟⁱ(X × Y; M)` is bijective for `i < n`** if `Y` is nonempty and
preconnected and `Ȟⁱ(Y; M) = 0` for `0 < i < n`. -/
theorem isIso_cohomologyMap_fst [Nonempty Y] [PreconnectedSpace Y] {n : ℕ}
    (hY : ∀ i, 0 < i → i < n → Subsingleton (cohomology PUnit.{1} Y ∅ M i)) {i : ℕ}
    (hi : i < n) :
    IsIso (cohomologyMap (G := PUnit.{1}) .rel M i (continuous_fst (X := X) (Y := Y))
      (fun _ _ => rfl) (empty_subset (Prod.fst ⁻¹' (∅ : Set X)))) := by
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  let s : X → X × Y := fun x => (x, y₀)
  have hs : Continuous s := continuous_id.prodMk continuous_const
  set p := cohomologyMap (G := PUnit.{1}) .rel M i (continuous_fst (X := X) (Y := Y))
    (fun _ _ => rfl) (empty_subset (Prod.fst ⁻¹' (∅ : Set X)))
  set q := cohomologyMap (G := PUnit.{1}) .rel M i hs (fun _ _ => rfl) (empty_subset (s ⁻¹' ∅))
  -- `s^* ∘ pr₁^* = id`
  have hqp : ∀ a, q.hom (p.hom a) = a := fun a => by
    have e := cohomologyMap_comp (G := PUnit.{1}) (k := .rel) (A := ∅) (B := ∅) (C := ∅) (M := M)
      (n := i) hs (fun _ _ => rfl) continuous_fst (fun _ _ => rfl) (continuous_fst.comp hs)
      (fun _ _ => rfl)
      (empty_subset _) (empty_subset _) (empty_subset _)
    rw [cohomologyMap_eq_id (k := .rel) (M := M) (n := i) (continuous_fst.comp hs) _ rfl] at e
    change (p ≫ q).hom a = a
    rw [← e]
    rfl
  -- `s^*` is injective
  let S : Set (X × Y) := univ ×ˢ {y₀}
  have hS : IsClosed S := isClosed_univ.prod isClosed_singleton
  let s' : X → S := fun x => ⟨(x, y₀), mem_univ x, rfl⟩
  have hs' : Continuous s' := hs.subtype_mk _
  let t' : S → X := fun z => z.1.1
  have ht' : Continuous t' := continuous_fst.comp continuous_subtype_val
  have hinj' := injective_cohomologyMap_of_leftInverse M (f := t') (g := s') ht' hs'
    (fun z => Subtype.ext (Prod.ext rfl z.2.2.symm)) i
  have hq : q = cohomologyRestriction S M i ≫ cohomologyMap (G := PUnit.{1}) .rel M i hs'
      (fun _ _ => rfl) (empty_subset _) :=
    cohomologyMap_comp (G := PUnit.{1}) (k := .rel) (A := ∅) (B := ∅) (C := ∅) (M := M)
      (n := i) hs' (fun _ _ => rfl) continuous_subtype_val (fun _ _ => rfl) hs (fun _ _ => rfl)
      (empty_subset _)
      (empty_subset _) (empty_subset _)
  have hvan : Subsingleton (cohomology PUnit.{1} (X × Y) S M i) :=
    subsingleton_cohomology_prod {y₀} M
      (fun j hj => subsingleton_cohomology_rel_singleton M y₀ hY hj) hi
  have hqinj : Function.Injective q.hom := by
    refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
    rw [hq, ModuleCat.hom_comp, LinearMap.comp_apply] at hz
    have hz' : (cohomologyRestriction S M i).hom z = 0 := hinj' (hz.trans (map_zero _).symm)
    obtain ⟨u, rfl⟩ := (exact_closedPair₁ S M i hS z).1 hz'
    rw [Subsingleton.elim u 0, map_zero]
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨fun a b hab => by rw [← hqp a, ← hqp b]; exact congrArg q.hom hab, fun z => ?_⟩
  exact ⟨q.hom z, hqinj (hqp (q.hom z))⟩

/-- **`pr₂^* : Ȟⁱ(X; M) → Ȟⁱ(Y × X; M)` is bijective for `i < n`** if `Y` is nonempty and
preconnected and `Ȟⁱ(Y; M) = 0` for `0 < i < n`. -/
theorem isIso_cohomologyMap_snd [Nonempty Y] [PreconnectedSpace Y] {n : ℕ}
    (hY : ∀ i, 0 < i → i < n → Subsingleton (cohomology PUnit.{1} Y ∅ M i)) {i : ℕ}
    (hi : i < n) :
    IsIso (cohomologyMap (G := PUnit.{1}) .rel M i (continuous_snd (X := Y) (Y := X))
      (fun _ _ => rfl) (empty_subset (Prod.snd ⁻¹' (∅ : Set X)))) := by
  have e := cohomologyMap_comp (G := PUnit.{1}) (k := .rel) (A := ∅) (B := ∅) (C := ∅) (M := M)
    (n := i) (Homeomorph.prodComm Y X).continuous (fun _ _ => rfl) continuous_fst (fun _ _ => rfl)
    continuous_snd (fun _ _ => rfl) (empty_subset _) (empty_subset _) (empty_subset _)
  have : IsIso (cohomologyMap (G := PUnit.{1}) .rel M i (Homeomorph.prodComm Y X).continuous
      (fun _ _ => rfl) (empty_subset _)) :=
    (cohomologyIsoOfHomeomorph .rel M i (Homeomorph.prodComm Y X)
      (preimage_empty)).isIso_hom
  have := isIso_cohomologyMap_fst (X := X) M hY hi
  exact e ▸ inferInstance

end TopComb.Cech
