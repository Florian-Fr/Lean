module

public import TopComb.BorelCech.GysinOver

/-!
# Equivariant maps of free actions and the cohomology of the orbit spaces

Let `G` be a compact path connected group with a Thom class of even degree `d`
(`Cech.EvenThom.IsThomGroup`; the circle, for instance), and `f : P' → P` an equivariant map of
paracompact Hausdorff `G`-spaces, where `P` has a finite slice covering. If `f` induces bijections
`Ȟⁿ(P, π⁻¹K; M) → Ȟⁿ(P', f⁻¹π⁻¹K; M)` for `n < N`, then the map `P'/G → P/G` of the orbit spaces
induces bijections `Ȟⁿ(P/G, K; M) → Ȟⁿ(P'/G, f̄⁻¹K; M)` for `n < N`: the five lemma for the Gysin
sequences of `P` and `P'`, by induction on `n`.

* `BorelCech.bijective_orbitQuotientMap`: the statement above.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Topology MulAction TauCeti TauCeti.MappingCylinder TopComb.Cech
  TopComb.Cech.EvenThom

universe u v

namespace TopComb.BorelCech

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [PathConnectedSpace G] {R : Type v} [CommRing R] {d : ℕ}
  {V : Cech.cohomology PUnit.{1} (PUnit.{u + 1} × OrbitCyl G G)
    (Prod.snd ⁻¹' orbitCylBottom G G) (Smith.fieldCoeff.{v, u} R) d} (hT : IsThomGroup G V)
  {P : Type u} [TopologicalSpace P] [MulAction G P] [ContinuousSMul G P] [T2Space P]
  [ParacompactSpace P] (h : HasSliceCover G P)
  {P' : Type u} [TopologicalSpace P'] [MulAction G P'] [ContinuousSMul G P'] [T2Space P']
  [ParacompactSpace P'] {f : P' → P} (hf : Continuous f)
  (hfe : ∀ (g : G) x, f (g • x) = g • f x) (M : ModuleCat.{max u v} R)
  {K : Set (orbitRel.Quotient G P)} (hK : IsClosed K) {N : ℕ}

include hT h hK in
/-- **Equivariant maps of free actions**: if the equivariant map `f : P' → P` induces bijections
`Ȟⁿ(P, π⁻¹K; M) → Ȟⁿ(P', f⁻¹π⁻¹K; M)` for `n < N`, the map of the orbit spaces induces bijections
`Ȟⁿ(P/G, K; M) → Ȟⁿ(P'/G, f̄⁻¹K; M)` for `n < N`, by the Gysin sequences. -/
theorem bijective_orbitQuotientMap
    (H : ∀ n < N, Function.Bijective (cohomologyMap .rel M n hf (punit_equivariant f)
      (subset_rfl : f ⁻¹' (orbitMk G P ⁻¹' K) ⊆ _)).hom) (n : ℕ) (hn : n < N) :
    Function.Bijective (cohomologyMap .rel M n (EvenThom.orbitQuotientMap hf hfe).continuous
      (punit_equivariant _) (subset_rfl : EvenThom.orbitQuotientMap hf hfe ⁻¹' K ⊆ _)).hom := by
  have h' := h.comap hf hfe
  have : T2Space (orbitRel.Quotient G P) := t2Space_orbitRel_quotient
  have : ParacompactSpace (orbitRel.Quotient G P) := paracompactSpace_orbitRel_quotient
  have : T2Space (orbitRel.Quotient G P') := t2Space_orbitRel_quotient
  have : ParacompactSpace (orbitRel.Quotient G P') := paracompactSpace_orbitRel_quotient
  have hK' : IsClosed (EvenThom.orbitQuotientMap hf hfe ⁻¹' K) :=
    hK.preimage (EvenThom.orbitQuotientMap hf hfe).continuous
  have hu := isThom_sliceThomClass hT h hK
  have hu' := isThom_sliceThomClass hT h' hK'
  have hff := cohomologyMap_sliceThomClass hT h hf hfe h'
  -- the squares
  have sq₁ : ∀ {i n : ℕ} (hi : d + i = n) (a : Cech.cohomology PUnit.{1} _ K M i),
      (cohomologyMap .rel M n (EvenThom.orbitQuotientMap hf hfe).continuous (punit_equivariant _)
        (subset_rfl : EvenThom.orbitQuotientMap hf hfe ⁻¹' K ⊆ _)).hom
          (FreeGysin.eulerCup M (sliceEuler hT h) K hi a) =
        FreeGysin.eulerCup M (sliceEuler hT h') _ hi ((cohomologyMap .rel M i
          (EvenThom.orbitQuotientMap hf hfe).continuous (punit_equivariant _)
          (subset_rfl : EvenThom.orbitQuotientMap hf hfe ⁻¹' K ⊆ _)).hom a) := fun hi a => by
    rw [← cohomologyMap_sliceEuler hT h hf hfe h']
    exact Cech.cohomologyMap_cup (EvenThom.orbitQuotientMap hf hfe).continuous
      (punit_equivariant _) _ _ _ _ _ _ hi _ _
  have sq₂ : ∀ (n : ℕ) (a : Cech.cohomology PUnit.{1} _ K M n),
      (cohomologyMap .rel M n hf (punit_equivariant f)
        (subset_rfl : f ⁻¹' (orbitMk G P ⁻¹' K) ⊆ _)).hom ((FreeGysin.orbitPullback M K n).hom a) =
      (FreeGysin.orbitPullback M (EvenThom.orbitQuotientMap hf hfe ⁻¹' K) n).hom
        ((cohomologyMap .rel M n (EvenThom.orbitQuotientMap hf hfe).continuous
          (punit_equivariant _) (subset_rfl : EvenThom.orbitQuotientMap hf hfe ⁻¹' K ⊆ _)).hom
            a) := fun n a => by
    have hc : Continuous fun x => orbitMk G P (f x) := (orbitMk G P).continuous.comp hf
    exact (cohomologyMap_cohomologyMap_apply M n hf (orbitMk G P).continuous hc (fun _ => rfl)
      _ _ (fun _ h => h) a).trans (cohomologyMap_cohomologyMap_apply M n (orbitMk G P').continuous
        (EvenThom.orbitQuotientMap hf hfe).continuous hc (fun _ => rfl) _ _ (fun _ h => h) a).symm
  have sq₃ := fun {i n : ℕ} (hi : d + i = n + 1) => FreeGysin.boundary_naturality M hK hK' hf hfe
    hff (subset_rfl : EvenThom.orbitQuotientMap hf hfe ⁻¹' K ⊆ _) hu hu' hi
  have ex₁ : ∀ {i n : ℕ} (hi : d + i = n), Function.Exact
      (FreeGysin.eulerCup M (sliceEuler hT h) K hi) (FreeGysin.orbitPullback M K n).hom :=
    FreeGysin.exact_eulerCup_pullback M hK hu
  have ex₁' : ∀ {i n : ℕ} (hi : d + i = n), Function.Exact
      (FreeGysin.eulerCup M (sliceEuler hT h') _ hi) (FreeGysin.orbitPullback M
        (EvenThom.orbitQuotientMap hf hfe ⁻¹' K) n).hom :=
    FreeGysin.exact_eulerCup_pullback M hK' hu'
  have ex₃' : ∀ {i n : ℕ} (hi : d + i = n + 1), Function.Exact (FreeGysin.boundary M hK' hu' hi)
      (FreeGysin.eulerCup M (sliceEuler hT h') _ hi) := FreeGysin.exact_boundary_eulerCup M hK' hu'
  have ex₂ := fun {i n : ℕ} (hi : d + i = n + 1) => FreeGysin.exact_pullback_boundary M hK hu hi
  have ex₂' := fun {i n : ℕ} (hi : d + i = n + 1) =>
    FreeGysin.exact_pullback_boundary M hK' hu' hi
  have ex₃ : ∀ {i n : ℕ} (hi : d + i = n + 1), Function.Exact (FreeGysin.boundary M hK hu hi)
      (FreeGysin.eulerCup M (sliceEuler hT h) K hi) := FreeGysin.exact_boundary_eulerCup M hK hu
  have hd := hT.pos
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hinj : Function.Injective (cohomologyMap .rel M n
        (EvenThom.orbitQuotientMap hf hfe).continuous (punit_equivariant _)
        (subset_rfl : EvenThom.orbitQuotientMap hf hfe ⁻¹' K ⊆ _)).hom := by
      refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
      have h₀ : (FreeGysin.orbitPullback M K n).hom x = 0 := by
        apply (H n hn).1
        rw [sq₂, hx, map_zero]
        exact (map_zero _).symm
      rcases lt_or_ge n d with hnd | hnd
      · exact FreeGysin.injective_orbitPullback M hK hu hnd (h₀.trans (map_zero _).symm)
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hnd
      obtain ⟨a, rfl⟩ := (ex₁ rfl x).1 h₀
      have h₁ := (sq₁ rfl a).symm.trans hx
      obtain ⟨m, hm⟩ : ∃ m, d + i = m + 1 := ⟨d + i - 1, by omega⟩
      have e₁ : ∀ {l : ℕ} (hl : d + i = l), FreeGysin.eulerCup M (sliceEuler hT h') _ hl
          ((cohomologyMap .rel M i (EvenThom.orbitQuotientMap hf hfe).continuous
            (punit_equivariant _) (subset_rfl : EvenThom.orbitQuotientMap hf hfe ⁻¹' K ⊆ _)).hom
              a) = 0 := by
        rintro _ rfl
        exact h₁
      have e₂ : ∀ {l : ℕ} (hl : d + i = l), FreeGysin.eulerCup M (sliceEuler hT h) K hl a = 0 →
          FreeGysin.eulerCup M (sliceEuler hT h) K (rfl : d + i = d + i) a = 0 := by
        rintro _ rfl h₂
        exact h₂
      obtain ⟨y', hy'⟩ := (ex₃' hm _).1 (e₁ hm)
      obtain ⟨y, rfl⟩ := (H m (by omega)).2 y'
      have ha := (ih i (by omega) (by omega)).1 ((sq₃ hm y).symm.trans hy')
      exact e₂ hm ((ex₃ hm a).2 ⟨y, ha⟩)
    refine ⟨hinj, fun x' => ?_⟩
    obtain ⟨y, hy⟩ := (H n hn).2 ((FreeGysin.orbitPullback M
      (EvenThom.orbitQuotientMap hf hfe ⁻¹' K) n).hom x')
    obtain ⟨x, rfl⟩ : ∃ x, (FreeGysin.orbitPullback M K n).hom x = y := by
      rcases lt_or_ge (n + 1) d with hnd | hnd
      · exact (FreeGysin.bijective_orbitPullback M hK hu hnd).2 y
      obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le hnd
      refine (ex₂ hi.symm y).1 ?_
      have h₀ := (sq₃ hi.symm y).symm.trans ((congrArg _ hy).trans
        ((ex₂' hi.symm _).2 ⟨x', rfl⟩))
      rcases (by omega : i = n ∨ i < n) with rfl | hin
      · exact hinj (h₀.trans (map_zero _).symm)
      · exact (ih i hin (by omega)).1 (h₀.trans (map_zero _).symm)
    rw [sq₂] at hy
    rcases lt_or_ge n d with hnd | hnd
    · exact ⟨x, FreeGysin.injective_orbitPullback M hK' hu' hnd hy⟩
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hnd
    obtain ⟨a', ha'⟩ := (ex₁' rfl (x' - (cohomologyMap .rel M (d + i)
      (EvenThom.orbitQuotientMap hf hfe).continuous (punit_equivariant _)
      (subset_rfl : EvenThom.orbitQuotientMap hf hfe ⁻¹' K ⊆ _)).hom x)).1
        (by rw [map_sub, hy, sub_self])
    obtain ⟨a, rfl⟩ := (ih i (by omega) (by omega)).2 a'
    refine ⟨x + FreeGysin.eulerCup M (sliceEuler hT h) K rfl a, ?_⟩
    rw [map_add, sq₁, ha', add_sub_cancel]

end TopComb.BorelCech
