module

public import TopComb.Cech.DiskThom
public import TopComb.Cech.ClosedUnionPair
public import TopComb.Cech.ClosedUnionSequence
public import TopComb.Cech.Tautness

@[expose] public section

/-!
# Classes of a closed set near a collar

Let `Y` be a compact Hausdorff space, `e : S × [0, 1] → Y` a closed embedding, `C ⊆ R` closed sets
of `Y` with `Y = e(S × [0, 1]) ∪ R`, and let `A ⊆ S` be closed with

`e⁻¹(C) = S × 0 ∪ A × [0, 1]`, `e⁻¹(R) = S × {0, 1} ∪ A × [0, 1]`.

Let `Q ⊆ R` be closed and contain `e(S × 1)`. If `Ȟᵐ⁺¹(Q) = 0` and the homomorphism
`Ȟᵐ(Q ∩ C) → Ȟᵐ(A)` of the map `a ↦ e(a, 1)` vanishes, then the restriction
`Ȟᵐ⁺²(Y, R) → Ȟᵐ⁺²(Y, C)` is injective (`TopComb.Cech.injective_restrictMap_of_collar`).

For a compact manifold `Y` with boundary `S` and the collar `e`, `Q` the complement of the open
collar and `C = ∂Y ∪ B`, duality turns this into the injectivity of `H_m(S ∖ B) → H_m(Y ∖ B)`.
-/

noncomputable section

open Set CategoryTheory Topology unitInterval

namespace TopComb.Cech

universe u v

variable {R₀ : Type v} [CommRing R₀] (M : ModuleCat.{max u v} R₀) (m : ℕ)

/-- **Naturality of the connecting map of a triple, on elements**: `f^* δ = δ f^*`. -/
theorem cohomologyMap_cohomologyInConnecting_apply {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] {A B : Set X} {A' B' : Set Y} {f : X → Y} (hf : Continuous f)
    (hBA : B ⊆ A) (hBA' : B' ⊆ A') (hA : A ⊆ f ⁻¹' A') (hB : B ⊆ f ⁻¹' B')
    (x : cohomologyIn PUnit.{1} Y hBA' M m) :
    (cohomologyMap .rel M (m + 1) hf (punit_equivariant f) hA).hom
        ((cohomologyInConnecting PUnit.{1} .rel hBA' M m).hom x) =
      (cohomologyInConnecting PUnit.{1} .rel hBA M m).hom
        ((cohomologyInMap .rel M m hf (punit_equivariant f) hBA hBA' hA hB).hom x) :=
  (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (cohomologyInMap_comp_cohomologyInConnecting
    (G := PUnit.{1}) (k := .rel) (M := M) (n := m) hf (punit_equivariant f) (hBA := hBA)
    (hBA' := hBA') hA hB)) x).symm

/-- **Classes of a pair through a space without cohomology**: let `j : S → Q` be a map, `S` a
Hausdorff space and `D ⊆ Q`. If `Ȟᵐ⁺¹(Q) = 0` and `Ȟᵐ(D) → Ȟᵐ(j⁻¹D)` vanishes, then
`Ȟᵐ⁺¹(Q, D) → Ȟᵐ⁺¹(S, j⁻¹D)` vanishes. -/
theorem cohomologyMap_eq_zero_of_restrict {S Q : Type u} [TopologicalSpace S]
    [TopologicalSpace Q] [T2Space S] {j : S → Q} (hj : Continuous j) {D : Set Q}
    {A : Set S} (hA : IsClosed A) (hAD : MapsTo j A D)
    (hQ : Subsingleton (cohomology PUnit.{1} Q ∅ M (m + 1)))
    (hzero : ∀ x : cohomology PUnit.{1} ↥D ∅ M m,
      (cohomologyMap .rel M m (hj.restrict hAD) (punit_equivariant _) (empty_subset _)).hom x = 0)
    (w : cohomology PUnit.{1} Q D M (m + 1)) :
    (cohomologyMap .rel M (m + 1) hj (punit_equivariant j) hAD).hom w = 0 := by
  obtain ⟨s, rfl⟩ := (exact_pair₃ PUnit.{1} .rel D M m w).1 (Subsingleton.elim _ _)
  rw [cohomologyMap_cohomologyInConnecting_apply M m hj (empty_subset A) (empty_subset D) hAD
    (empty_subset _)]
  refine (congrArg _ ?_).trans (map_zero _)
  have hiA := (ConcreteCategory.isIso_iff_bijective _).1 (isIso_cohomologyInMap_subtypeVal A M m hA)
  apply hiA.1
  refine Eq.trans ?_ (map_zero _).symm
  refine (cohomologyInMap_cohomologyInMap_apply M m continuous_subtype_val hj
    (hj.comp continuous_subtype_val) (fun _ => rfl) (empty_subset _) (empty_subset _)
    (empty_subset _) _ _ _ _ (fun x _ => hAD x.2) (empty_subset _) s).trans ?_
  refine (cohomologyInMap_cohomologyInMap_apply M m (hj.restrict hAD) continuous_subtype_val
    (hj.comp continuous_subtype_val) (fun _ => rfl) (empty_subset _) (empty_subset (univ : Set D))
    (empty_subset D) (fun _ _ => trivial) (empty_subset _) (fun x _ => x.2) (empty_subset _)
    _ _ s).symm.trans ?_
  obtain ⟨t, ht⟩ := (bijective_cohomologyToIn_univ M m (∅ : Set D)).2
    ((cohomologyInMap .rel M m continuous_subtype_val (punit_equivariant _)
      (empty_subset (univ : Set D)) (empty_subset D) (fun x _ => x.2) (empty_subset _)).hom s)
  rw [← ht]
  refine (cohomologyInMap_cohomologyToIn' M m (hj.restrict hAD) (fun _ _ => trivial)
    (empty_subset _) t).trans ?_
  rw [hzero t, map_zero]

variable {S Y : Type u} [TopologicalSpace S] [TopologicalSpace Y] [T2Space S] [T2Space Y]
  [CompactSpace S] [CompactSpace Y] {e : S × I → Y} (he : IsClosedEmbedding e) {A : Set S}
  (hA : IsClosed A) {Q C R : Set Y} (hC : IsClosed C) (hR : IsClosed R)
  (hCR : C ⊆ R) (hQR : Q ⊆ R) (hcov : range e ∪ R = univ)
  (heC : ∀ p : S × I, e p ∈ C ↔ p.2 = 0 ∨ p.1 ∈ A)
  (heR : ∀ p : S × I, e p ∈ R ↔ p.2 = 0 ∨ p.2 = 1 ∨ p.1 ∈ A)
  (heQ : ∀ s : S, e (s, 1) ∈ Q)

omit [T2Space S] [T2Space Y] [CompactSpace S] [CompactSpace Y] [TopologicalSpace S]
  [TopologicalSpace Y] in
include heC heQ in
theorem collar_mapsTo : MapsTo (fun s : S => e (s, 1)) A (Q ∩ C) :=
  fun s hs => ⟨heQ s, (heC (s, 1)).2 (Or.inr hs)⟩

include hA hC hR hQR hcov heR in
/-- **Classes that vanish on a collar**: with the notation above, if `Ȟᵐ⁺¹(Q) = 0` and
`Ȟᵐ(Q ∩ C) → Ȟᵐ(A)` vanishes, then `Ȟᵐ⁺²(Y, R) → Ȟᵐ⁺²(Y, C)` is injective. -/
theorem injective_restrictMap_of_collar
    (hQs : Subsingleton (cohomology PUnit.{1} ↥Q ∅ M (m + 1)))
    (hzero : ∀ x : cohomology PUnit.{1} ↥(Q ∩ C) ∅ M m,
      (cohomologyMap .rel M m ((he.continuous.comp (Continuous.prodMk_left 1)).restrict
        (collar_mapsTo heC heQ)) (punit_equivariant _) (empty_subset _)).hom x = 0) :
    Function.Injective (restrictMap M (m + 1 + 1) hCR) := by
  have hi : Continuous fun s : S => (s, (1 : I)) := Continuous.prodMk_left 1
  refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
  obtain ⟨r, rfl⟩ := (exact_connecting_cohomologyMapOfSubset PUnit.{1} .rel hCR M (m + 1) w).1 hw
  -- the restriction to the collar is an excision
  have hexc := bijective_cohomologyInMap_of_isClosedEmbedding_of_subset M (m + 1 + 1) he hR
    (subset_univ R) (subset_univ _) hcov.ge rfl
  apply (bijective_cohomologyToIn_univ M (m + 1 + 1) R).1
  apply hexc.1
  rw [map_zero, map_zero]
  refine (cohomologyInMap_cohomologyToIn' M (m + 1 + 1) he.continuous _ subset_rfl _).trans ?_
  refine (congrArg _ ?_).trans (map_zero _)
  rw [cohomologyMap_cohomologyInConnecting_apply M (m + 1) he.continuous
    (preimage_mono hCR : e ⁻¹' C ⊆ e ⁻¹' R) hCR subset_rfl subset_rfl]
  refine (congrArg _ ?_).trans (map_zero _)
  -- the pair `(e⁻¹R, e⁻¹C)` is `(S, A)` up to excision
  have hie : IsClosedEmbedding fun s : S => (s, (1 : I)) :=
    hi.isClosedEmbedding fun s t h => congrArg Prod.fst h
  have hAe : (fun s : S => (s, (1 : I))) ⁻¹' (e ⁻¹' C) = A := by
    ext s
    refine (heC (s, 1)).trans ⟨fun h => h.resolve_left one_ne_zero, Or.inr⟩
  have hexc' := bijective_cohomologyInMap_of_isClosedEmbedding_of_subset M (m + 1) hie
    (hC.preimage he.continuous) (preimage_mono hCR : e ⁻¹' C ⊆ e ⁻¹' R)
    (by rintro _ ⟨s, rfl⟩; exact (heR _).2 (Or.inr (Or.inl rfl)))
    (by
      rintro ⟨s, t⟩ h
      rcases (heR _).1 h with h | h | h
      · exact Or.inr ((heC _).2 (Or.inl h))
      · exact Or.inl ⟨s, Prod.ext rfl h.symm⟩
      · exact Or.inr ((heC _).2 (Or.inr h))) hAe
  apply hexc'.1
  rw [map_zero]
  -- this restriction factors through `Q`
  have hj : Continuous fun s : S => (⟨e (s, 1), heQ s⟩ : Q) :=
    (he.continuous.comp hi).subtype_mk _
  have hAD : MapsTo (fun s : S => (⟨e (s, 1), heQ s⟩ : Q)) A (Subtype.val ⁻¹' C) :=
    fun s hs => (heC (s, 1)).2 (Or.inr hs)
  refine (cohomologyInMap_cohomologyInMap_apply M (m + 1) hi he.continuous
    (he.continuous.comp hi) (fun _ => rfl) (subset_univ A) _ hCR _ _ _ _
    (fun s _ => hQR (heQ s)) hAD r).trans ?_
  refine (cohomologyInMap_cohomologyInMap_apply M (m + 1) hj continuous_subtype_val
    (he.continuous.comp hi) (fun _ => rfl) (subset_univ A)
    (subset_univ (Subtype.val ⁻¹' C : Set Q)) hCR (fun _ _ => trivial) hAD (fun x _ => hQR x.2)
    subset_rfl _ _ r).symm.trans ?_
  obtain ⟨t, ht⟩ := (bijective_cohomologyToIn_univ M (m + 1) (Subtype.val ⁻¹' C : Set Q)).2
    ((cohomologyInMap .rel M (m + 1) continuous_subtype_val (punit_equivariant _)
      (subset_univ (Subtype.val ⁻¹' C : Set Q)) hCR (fun x _ => hQR x.2) subset_rfl).hom r)
  rw [← ht]
  refine (cohomologyInMap_cohomologyToIn' M (m + 1) hj (fun _ _ => trivial) hAD t).trans ?_
  refine (congrArg _ ?_).trans (map_zero _)
  refine cohomologyMap_eq_zero_of_restrict M m hj hA hAD hQs
    (fun x => ?_) t
  -- the trace of `C` on `Q` as a subset of `Y`
  let k : C(↥(Q ∩ C), ↥(Subtype.val ⁻¹' C : Set Q)) :=
    ⟨fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩, by fun_prop⟩
  refine (cohomologyMap_apply_comp ((he.continuous.comp hi).restrict (collar_mapsTo heC heQ))
    k.continuous (hj.restrict hAD) (fun _ => rfl) (empty_subset _) (empty_subset _)
    (empty_subset _) x).symm.trans (hzero _)

end TopComb.Cech
