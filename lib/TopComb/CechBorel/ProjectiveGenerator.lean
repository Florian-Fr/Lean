module

public import TopComb.CechBorel.ProjectiveInequality
public import TopComb.CechBorel.ProjectiveLift
public import TopComb.CechBorel.ProjectiveStructure
public import TopComb.Cech.UnitSpheres

/-!
# The lift of the generator of a cohomology projective space

Let `G` have prime order `p` and act on a space `X` with `X ∼_p Pʰ(n)`, `n ≥ 1`, and with a fixed
point `x`. The generator `a ∈ Ȟⁿ(X; ℤ_p)` is the restriction of a class `α ∈ Ȟⁿ_G(X; ℤ_p)`
(`TopComb.CechBorel.exists_lift_generator`): the groups `Ȟⁱ(X, x; ℤ_p)` vanish for `i < n`, and
`Ȟⁿ(X, x; ℤ_p)` has rank one, so that the classes of `Ȟⁿ(X, x; ℤ_p)` lift. This belongs to the
proof of Theorem VII.3.1 of G. E. Bredon, *Introduction to Compact Transformation Groups*
(Academic Press, 1972), p. 379.
-/

@[expose] public section

noncomputable section

open CategoryTheory DirectSum TopComb.Smith
open scoped Pointwise

universe u

namespace TopComb

section Pair

open Cech

variable {R : Type} [CommRing R] {X : Type u} [TopologicalSpace X] (M : ModuleCat.{u} R)

/-- The map `Ȟⁿ(X, S) → Ȟⁿ(X)` is the map of the identity of `X`. -/
theorem Cech.cohomologyMap_id_eq_ofSubset (S : Set X) (n : ℕ) :
    Cech.cohomologyMap (G := PUnit.{1}) (X := X) (Y := X) (A := ∅) (B := S) .rel M n continuous_id
        (fun _ _ => rfl) (Set.empty_subset _) =
      cohomologyMapOfSubset PUnit.{1} .rel (Set.empty_subset S) M n := by
  have h := cohomologyMap_comp_cohomologyMapOfSubset (G := PUnit.{1}) (k := .rel) (M := M) (n := n)
    (X := X) (Y := X) (A := ∅) (B := ∅) (A' := S) (B' := ∅) continuous_id (fun _ _ => rfl)
    (hBA := subset_rfl) (hBA' := Set.empty_subset S) (Set.empty_subset _) (Set.empty_subset _)
  have h0 : cohomologyMapOfSubset PUnit.{1} .rel (subset_refl (∅ : Set X)) M n = 𝟙 _ :=
    restrictMap_id M n ∅
  have h1 := cohomologyMap_id (G := PUnit.{1}) (X := X) (k := .rel) (A := ∅) (M := M) (n := n)
    continuous_id (fun _ _ => rfl) (Set.empty_subset _)
  rw [h0, Category.comp_id] at h
  exact h.trans ((congrArg (_ ≫ ·) h1).trans (Category.comp_id _))

variable [T2Space X] (x : X)

/-- **Cohomology relative to a point**: `Ȟⁿ(X, x) → Ȟⁿ(X)` is injective. -/
theorem Cech.injective_ofSubset_singleton (n : ℕ) : Function.Injective
    (cohomologyMapOfSubset PUnit.{1} .rel (Set.empty_subset ({x} : Set X)) M n).hom := by
  cases n with
  | zero => exact injective_cohomologyMapOfSubset_zero .rel (Set.empty_subset _) M
  | succ n =>
    refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
    obtain ⟨z, rfl⟩ := (exact_closedPair₃ ({x} : Set X) M n isClosed_singleton y).1 hy
    obtain ⟨w, rfl⟩ := surjective_cohomologyRestriction_singleton M x n z
    exact (exact_closedPair₂ ({x} : Set X) M n isClosed_singleton).apply_apply_eq_zero w

/-- **Cohomology relative to a point**: `Ȟⁿ(X, x) → Ȟⁿ(X)` is onto for `n ≥ 1`. -/
theorem Cech.surjective_ofSubset_singleton {n : ℕ} (hn : 1 ≤ n) : Function.Surjective
    (cohomologyMapOfSubset PUnit.{1} .rel (Set.empty_subset ({x} : Set X)) M n).hom := by
  intro y
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.1 hn)
  have : Unique ({x} : Set X) := Set.uniqueSingleton x
  have h0 : Subsingleton (cohomology PUnit.{1} PUnit.{u + 1} ∅ M (m + 1)) :=
    ModuleCat.subsingleton_of_isZero (isZero_cohomology_point M m)
  have h1 : Subsingleton (cohomology PUnit.{1} ({x} : Set X) ∅ M (m + 1)) :=
    (bijective_pointCohomologyMap (Y := ({x} : Set X)) M (m + 1)).2.subsingleton
  exact (exact_closedPair₁ ({x} : Set X) M (m + 1) isClosed_singleton y).1 (Subsingleton.elim _ _)

end Pair

namespace CechBorel

section Naturality

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] {X Y : Type u} [TopologicalSpace X]
  [TopologicalSpace Y] [MulAction G X] [MulAction G Y]

/-- **The restriction to the fibre is natural** in equivariant maps of pairs. -/
theorem toCech_naturality {f : X → Y} (hf : Continuous f) (hfe : ∀ (g : G) x, f (g • x) = g • f x)
    {A : Set X} {B : Set Y} (hAB : A ⊆ f ⁻¹' B) (n : ℕ) (y : HG p G B n) :
    (toCech (G := G) A (Fp.{u} p) n).hom ((cohomologyInMap (MonoidHom.id G) hf hfe
      (A := Set.univ) (A' := Set.univ) (Set.subset_univ _) hAB
        (CoeffHom.id (trivialCoeff G (Fp.{u} p))) n).hom y) =
      (Cech.cohomologyMap (G := PUnit.{1}) .rel (Fp.{u} p) n hf (fun _ _ => rfl) hAB).hom
        ((toCech (G := G) B (Fp.{u} p) n).hom y) := by
  have h₁ := cohomologyInMap_comp (α := (1 : PUnit.{1} →* G)) (β := MonoidHom.id G)
    (f := (id : X → X)) (f' := f) (A := Set.univ) (B := A) (A' := Set.univ) (B' := A)
    (A'' := Set.univ) (B'' := B) continuous_id (fun _ x => (one_smul G x).symm) hf hfe
    (hf.comp continuous_id) (fun _ x => (one_smul G (f x)).symm) subset_rfl subset_rfl
    (Set.subset_univ _) hAB (Set.subset_univ _) hAB
    (CoeffHom.id (trivialCoeff G (Fp.{u} p)))
    (CoeffHom.ofTrivial _ (LinearMap.id : Fp.{u} p →ₗ[ZMod p] Fp.{u} p)) n
  have h₂ := cohomologyInMap_comp (α := MonoidHom.id PUnit.{1}) (β := (1 : PUnit.{1} →* G))
    (f := f) (f' := (id : Y → Y)) (A := Set.univ) (B := A) (A' := Set.univ) (B' := B)
    (A'' := Set.univ) (B'' := B) hf (fun _ _ => rfl) continuous_id
    (fun _ x => (one_smul G x).symm) (continuous_id.comp hf)
    (fun _ x => (one_smul G (f x)).symm) (Set.subset_univ _) hAB subset_rfl subset_rfl
    (Set.subset_univ _) hAB
    (CoeffHom.ofTrivial _ (LinearMap.id : Fp.{u} p →ₗ[ZMod p] Fp.{u} p))
    (CoeffHom.id (trivialCoeff PUnit.{1} (Fp.{u} p))) n
  have h₃ := h₁.symm.trans h₂
  have e : cohomologyInMap (MonoidHom.id G) hf hfe (A := Set.univ) (A' := Set.univ)
      (Set.subset_univ _) hAB (CoeffHom.id (trivialCoeff G (Fp.{u} p))) n ≫
        toCech (G := G) A (Fp.{u} p) n = toCech (G := G) B (Fp.{u} p) n ≫
          Cech.cohomologyMap (G := PUnit.{1}) .rel (Fp.{u} p) n hf (fun _ _ => rfl) hAB := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg
      (· ≫ (trivialGroupIso A (Fp.{u} p) n).hom) h₃).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (trivialGroupIso_naturality hf hAB n)).trans (Category.assoc _ _ _).symm)
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e) y

/-- The restriction to the fibre commutes with the ring maps. -/
theorem toCech_borelGroupMap {f : X → Y} (hf : Continuous f)
    (hfe : ∀ (g : G) x, f (g • x) = g • f x) (n : ℕ) (y : BorelGroup p G Y n) :
    (toCech (G := G) (∅ : Set X) (Fp.{u} p) n).hom (borelGroupMap hf hfe n y) =
      Cech.groupMap hf n ((toCech (G := G) (∅ : Set Y) (Fp.{u} p) n).hom y) :=
  toCech_naturality hf hfe (Set.empty_subset _) n y

end Naturality

section Generator

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] {X : Type u} [TopologicalSpace X]

/-- The components of a homogeneous element of a cohomology projective space: a class of degree
`i` is zero unless `i = jn` with `j ≤ h`, and then it is a multiple of `aʲ`. -/
theorem subsingleton_of_bijective_powers {R : Type} [CommRing R] {h n : ℕ}
    {a : Cech.CohomologyGroup (R) X n}
    (ha : Function.Bijective fun c : Fin (h + 1) → R =>
      ∑ j, c j • DirectSum.of (Cech.CohomologyGroup (R) X) n a ^ (j : ℕ)) {i : ℕ}
    (hi : ∀ j ≤ h, i ≠ j * n) : Subsingleton (Cech.CohomologyGroup (R) X i) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨c, hc⟩ := ha.2 (DirectSum.of (Cech.CohomologyGroup (R) X) i x)
  refine DirectSum.of_injective i ((degreePart_of_same (R := R) i x).symm.trans ?_)
  rw [← hc, map_sum, map_zero]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [map_smul, degreePart_pow_ne a (hi j (Nat.lt_succ_iff.1 j.2)), smul_zero]

variable [MulAction G X] [T2Space X] [ContinuousConstSMul G X]

/-- **The generator lifts** (Bredon, *Introduction to Compact Transformation Groups*, p. 379). -/
theorem exists_lift_generator (hG : Nat.card G = p) {h n : ℕ} (hn : 1 ≤ n)
    {a : Cech.CohomologyGroup (ZMod p) X n} (ha : Function.Bijective fun c : Fin (h + 1) → ZMod p =>
      ∑ j, c j • DirectSum.of (Cech.CohomologyGroup (ZMod p) X) n a ^ (j : ℕ))
    (hF : (MulAction.fixedPoints G X).Nonempty) :
    ∃ α : BorelGroup p G X n, (toCech (G := G) (∅ : Set X) (Fp.{u} p) n).hom α = a := by
  obtain ⟨x, hx⟩ := hF
  have hmul : ∀ i (y : Cech.CohomologyGroup (ZMod p) X i), ∃ c : Fin (h + 1) → ZMod p,
      DirectSum.of (Cech.CohomologyGroup (ZMod p) X) i y =
        ∑ j, c j • DirectSum.of (Cech.CohomologyGroup (ZMod p) X) n a ^ (j : ℕ) :=
    fun i y => (ha.2 _).imp fun _ h => h.symm
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · have := subsingleton_of_bijective_powers (i := n) ha fun j hj => by
      rw [Nat.le_zero.1 hj, zero_mul]
      omega
    exact ⟨0, Subsingleton.elim _ _⟩
  have hA : ∀ g : G, g • ({x} : Set X) ⊆ {x} := fun g => by
    rw [Set.smul_set_singleton, hx g]
  let r : ∀ i, Cech.cohomology PUnit.{1} X {x} (Fp.{u} p) i →ₗ[ZMod p]
      Cech.CohomologyGroup (ZMod p) X i := fun i => (Cech.cohomologyMapOfSubset PUnit.{1} .rel
    (Set.empty_subset ({x} : Set X)) (Fp.{u} p) i).hom
  have hri : ∀ i, Function.Injective (r i) := Cech.injective_ofSubset_singleton _ x
  have hrs : Function.Surjective (r n) := Cech.surjective_ofSubset_singleton _ x hn
  have hlow : ∀ i < n, Subsingleton (Cech.cohomology PUnit.{1} X {x} (Fp.{u} p) i) := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · refine subsingleton_of_forall_eq 0 fun y => hri 0 ?_
      obtain ⟨c, hc⟩ := hmul 0 (r 0 y)
      have h1 : r 0 y = c 0 • Cech.one PUnit.{1} X (ZMod p) := by
        refine DirectSum.of_injective 0 ((degreePart_of_same (R := ZMod p) 0 _).symm.trans ?_)
        have h2 := degreePart_sum_pow (R := ZMod p) a hn c 0
        rw [zero_mul, dite_eq_left (Nat.succ_pos h), pow_zero] at h2
        exact (congrArg _ hc).trans (h2.trans ((DirectSum.lof (ZMod p) ℕ
          (Cech.CohomologyGroup (ZMod p) X) 0).map_smul _ _).symm)
      have h2 := (Cech.exact_closedPair₁ ({x} : Set X) (Fp.{u} p) 0
        isClosed_singleton).apply_apply_eq_zero y
      have h3 : Cech.groupMap (R := ZMod p) (continuous_subtype_val :
          Continuous (Subtype.val : ({x} : Set X) → X)) 0 (r 0 y) = 0 := h2
      rw [h1, map_smul, Cech.groupMap_one] at h3
      have : Nonempty ({x} : Set X) := ⟨⟨x, rfl⟩⟩
      rw [h1, (smul_eq_zero.1 h3).resolve_right (Cech.one_ne_zero_of_nonempty (k := ZMod p)),
        zero_smul, map_zero]
    · have := subsingleton_of_bijective_powers (i := i) ha fun j _ hij => by
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · omega
        · have := Nat.le_mul_of_pos_left n hj
          omega
      exact (hri i).subsingleton
  have ha0 : a ≠ 0 := by
    rintro rfl
    have h1 := @ha.1 (Pi.single ⟨1, by omega⟩ 1) 0 (by
      refine (Finset.sum_eq_zero fun j _ => ?_).trans
        (Finset.sum_eq_zero fun j _ => zero_smul (ZMod p) _).symm
      by_cases hj : j = ⟨1, by omega⟩
      · rw [hj, pow_one, map_zero, smul_zero]
      · rw [Pi.single_eq_of_ne hj, zero_smul])
    have h2 := congrFun h1 ⟨1, by omega⟩
    rw [Pi.single_eq_same] at h2
    exact one_ne_zero h2
  have hrank : Module.finrank (ZMod p) (Cech.CohomologyGroup (ZMod p) X n) = 1 := by
    refine (finrank_eq_one_iff_of_ne_zero' a ha0).2 fun y => ?_
    obtain ⟨c, hc⟩ := hmul n y
    refine ⟨c ⟨1, by omega⟩, DirectSum.of_injective n ?_⟩
    have h2 := degreePart_sum_pow (R := ZMod p) a hn c 1
    rw [one_mul, dite_eq_left (show 1 < h + 1 by omega), pow_one] at h2
    exact ((DirectSum.lof (ZMod p) ℕ (Cech.CohomologyGroup (ZMod p) X) n).map_smul _ _).trans
      (h2.symm.trans ((congrArg _ hc.symm).trans
      (degreePart_of_same (R := ZMod p) n y)))
  have hrank' : Module.finrank (ZMod p) (Cech.cohomology PUnit.{1} X {x} (Fp.{u} p) n) = 1 :=
    (LinearEquiv.ofBijective (r n) ⟨hri n, hrs⟩).finrank_eq.trans hrank
  obtain ⟨b, hb⟩ := hrs a
  obtain ⟨β, hβ⟩ := surjective_toCech_of_lowest hG hA n hlow hrank' b
  refine ⟨(cohomologyInMap (MonoidHom.id G) continuous_id (fun _ _ => rfl) (A := Set.univ)
    (A' := Set.univ) (Set.subset_univ _) (Set.empty_subset _)
      (CoeffHom.id (trivialCoeff G (Fp.{u} p))) n).hom β, ?_⟩
  rw [toCech_naturality continuous_id (fun _ _ => rfl) (Set.empty_subset _) n β,
    Cech.cohomologyMap_id_eq_ofSubset, hβ]
  exact hb

end Generator

end CechBorel

end TopComb
