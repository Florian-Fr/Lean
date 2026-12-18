module

public import TopComb.Cech.OrbitCylinderCohomology

/-!
# The braid diagram of a triple

Bredon, *Introduction to Compact Transformation Groups*, Section III.10 (pp. 160–162): the
exact sequence of a triple `(Y, S, B)` and the exact sequences of its pairs form a commutative
braid diagram (Figure III-3), from which the Smith–Gysin sequence is extracted by a diagram chase
once one group is replaced through an isomorphism (Figure III-4; Wall's braid lemma).

Only two strands of the braid are needed for the chase: the sequences of `(Y, S)` and `(Y, B)`
(relative to `B₀ ⊆ B ⊆ S`, for the relative forms), joined by the restrictions
`j^* : Ȟⁿ(Y, S) → Ȟⁿ(Y, B)` and `r : Ȟⁿ_Y(S, B₀) → Ȟⁿ_Y(B, B₀)` and the identity of
`Ȟⁿ(Y, B₀)`. Algebraically (`TopComb.braid_exact₁`, `₂`, `₃`): two exact sequences

`P → D → E → P' → D'` and `Q → D → H → Q' → D'`

with maps `j : P' → Q'`, `r : E → H` making the squares commute give the exact sequence

`Q → E → P' × H → Q' → E'`, with maps `b ∘ a'`, `(c, r)` and `(p, h) ↦ j p − c' h`.

For Čech cohomology this is the sequence (`Cech.exact_tripleBraid₁`, `₂`, `₃`)

`Ȟⁿ(Y, B) → Ȟⁿ_Y(S, B₀) → Ȟⁿ⁺¹(Y, S) × Ȟⁿ_Y(B, B₀) → Ȟⁿ⁺¹(Y, B) → Ȟⁿ⁺¹_Y(S, B₀)`,

which for `Y = M_π`, `S = X' ∪ M_A`, `B = F ∪ M_A`, `B₀ = M_A` becomes the Smith–Gysin sequence
(10.6) after the replacements of `Cech/OrbitCylinderCohomology.lean` and Lemma III.10.4. The
remaining commutativity relations of Figure III-3 are `Cech.tripleBraid_triangle` and
`Cech.tripleBraid_connecting`.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory

universe u v

namespace TopComb

section Algebra

variable {R : Type*} [CommRing R] {P D E P' D' Q H Q' E' : Type*} [AddCommGroup P]
  [AddCommGroup D] [AddCommGroup E] [AddCommGroup P'] [AddCommGroup D'] [AddCommGroup Q]
  [AddCommGroup H] [AddCommGroup Q'] [AddCommGroup E'] [Module R P] [Module R D] [Module R E]
  [Module R P'] [Module R D'] [Module R Q] [Module R H] [Module R Q'] [Module R E']

/-- **The braid lemma, exactness at `E`**: for exact `D → E → P'`, exact `Q → D → H` and
`r : E → H` with `b' = r ∘ b`, the sequence `Q → E → P' × H` with maps `b ∘ a'` and `(c, r)` is
exact. -/
theorem braid_exact₁ {b : D →ₗ[R] E} {c : E →ₗ[R] P'} {a' : Q →ₗ[R] D}
    {b' : D →ₗ[R] H} {r : E →ₗ[R] H} (hbc : Function.Exact b c) (ha'b' : Function.Exact a' b')
    (hr : b' = r ∘ₗ b) : Function.Exact (b ∘ₗ a') (c.prod r) := by
  intro e
  refine ⟨fun he => ?_, ?_⟩
  · have hc : c e = 0 := congrArg Prod.fst he
    have hre : r e = 0 := congrArg Prod.snd he
    obtain ⟨d, rfl⟩ := (hbc e).1 hc
    have hb' : b' d = 0 := by rw [hr]; exact hre
    obtain ⟨q, rfl⟩ := (ha'b' d).1 hb'
    exact ⟨q, rfl⟩
  · rintro ⟨q, rfl⟩
    refine Prod.ext ((hbc _).2 ⟨_, rfl⟩) ?_
    change r (b (a' q)) = 0
    rw [← LinearMap.comp_apply r b, ← hr]
    exact (ha'b' _).2 ⟨q, rfl⟩

/-- **The braid lemma, exactness at `P' × H`**: for exact `D → E → P' → D'`, exact
`D → H → Q' → D'`, `j : P' → Q'` and `r : E → H` with `b' = r ∘ b`, `j ∘ c = c' ∘ r` and
`a₁ = a₁' ∘ j`, the sequence `E → P' × H → Q'` with maps `(c, r)` and `(p, h) ↦ j p − c' h` is
exact. -/
theorem braid_exact₂ {b : D →ₗ[R] E} {c : E →ₗ[R] P'} {a₁ : P' →ₗ[R] D'} {b' : D →ₗ[R] H}
    {c' : H →ₗ[R] Q'} {a₁' : Q' →ₗ[R] D'} {j : P' →ₗ[R] Q'} {r : E →ₗ[R] H}
    (hbc : Function.Exact b c) (hca : Function.Exact c a₁) (hb'c' : Function.Exact b' c')
    (hc'a' : Function.Exact c' a₁') (hr : b' = r ∘ₗ b) (hj : j ∘ₗ c = c' ∘ₗ r)
    (ha : a₁ = a₁' ∘ₗ j) : Function.Exact (c.prod r) (j.coprod (-c')) := by
  rintro ⟨p, h⟩
  refine ⟨fun hph => ?_, ?_⟩
  · have hph' : j p = c' h := by
      have : j p + -c' h = 0 := hph
      rwa [← sub_eq_add_neg, sub_eq_zero] at this
    have ha₁ : a₁ p = 0 := by
      rw [ha, LinearMap.comp_apply, hph']
      exact (hc'a' _).2 ⟨h, rfl⟩
    obtain ⟨e₀, rfl⟩ := (hca p).1 ha₁
    have hc' : c' (h - r e₀) = 0 := by
      rw [map_sub, ← LinearMap.comp_apply c' r, ← hj, LinearMap.comp_apply, ← hph', sub_self]
    obtain ⟨d, hd⟩ := (hb'c' _).1 hc'
    refine ⟨e₀ + b d, Prod.ext ?_ ?_⟩
    · change c (e₀ + b d) = c e₀
      rw [map_add, (hbc _).2 ⟨d, rfl⟩, add_zero]
    · change r (e₀ + b d) = h
      rw [map_add, ← LinearMap.comp_apply r b, ← hr, hd, add_sub_cancel]
  · rintro ⟨e, he⟩
    rw [← he]
    change j (c e) + -c' (r e) = 0
    rw [← LinearMap.comp_apply j c, hj, LinearMap.comp_apply, add_neg_cancel]

/-- **The braid lemma, exactness at `Q'`**: for exact `P' → D' → E'`, exact `H → Q' → D'` and
`j : P' → Q'` with `a₁ = a₁' ∘ j`, the sequence `P' × H → Q' → E'` with maps
`(p, h) ↦ j p − c' h` and `b₁ ∘ a₁'` is exact. -/
theorem braid_exact₃ {a₁ : P' →ₗ[R] D'} {b₁ : D' →ₗ[R] E'} {c' : H →ₗ[R] Q'}
    {a₁' : Q' →ₗ[R] D'} {j : P' →ₗ[R] Q'} (hab : Function.Exact a₁ b₁)
    (hc'a' : Function.Exact c' a₁') (ha : a₁ = a₁' ∘ₗ j) :
    Function.Exact (j.coprod (-c')) (b₁ ∘ₗ a₁') := by
  intro q
  refine ⟨fun hq => ?_, ?_⟩
  · obtain ⟨p, hp⟩ := (hab _).1 hq
    have h0 : a₁' (q - j p) = 0 := by
      rw [map_sub, ← LinearMap.comp_apply a₁' j, ← ha, hp, sub_self]
    obtain ⟨h, hh⟩ := (hc'a' _).1 h0
    refine ⟨(p, -h), ?_⟩
    change j p + -c' (-h) = q
    rw [map_neg, neg_neg, hh, add_sub_cancel]
  · rintro ⟨⟨p, h⟩, rfl⟩
    change b₁ (a₁' (j p + -c' h)) = 0
    rw [map_add, map_neg, (hc'a' _).2 ⟨h, rfl⟩, neg_zero, add_zero,
      ← LinearMap.comp_apply a₁' j, ← ha]
    exact (hab _).2 ⟨p, rfl⟩

end Algebra

namespace Cech

section Braid

variable {Y : Type u} [TopologicalSpace Y] {B₀ B S : Set Y} (h₀ : B₀ ⊆ B) (h₁ : B ⊆ S)
  {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R) (n : ℕ)

/-- **The restriction `r : Ȟⁿ_Y(S, B₀) → Ȟⁿ_Y(B, B₀)`** of the braid diagram, the map of the
identity of `Y`. -/
abbrev tripleBraidRestrict :
    cohomologyIn PUnit.{1} Y (h₀.trans h₁) M n ⟶ cohomologyIn PUnit.{1} Y h₀ M n :=
  cohomologyInMap (G := PUnit.{1}) .rel M n continuous_id (fun _ _ => rfl) h₀ (h₀.trans h₁)
    (h₁ : B ⊆ id ⁻¹' S) (subset_rfl : B₀ ⊆ id ⁻¹' B₀)

/-- **The first map of the braid sequence**, `Ȟⁿ(Y, B) → Ȟⁿ(Y, B₀) → Ȟⁿ_Y(S, B₀)`
(`q^* = j^* π₁^*` of Bredon, p. 162, before the replacements). -/
abbrev tripleBraidMap₁ :
    cohomology PUnit.{1} Y B M n ⟶ cohomologyIn PUnit.{1} Y (h₀.trans h₁) M n :=
  cohomologyMapOfSubset PUnit.{1} .rel h₀ M n ≫ cohomologyToIn PUnit.{1} .rel (h₀.trans h₁) M n

/-- **The second map of the braid sequence**, `Ȟⁿ_Y(S, B₀) → Ȟⁿ⁺¹(Y, S) × Ȟⁿ_Y(B, B₀)`, the
connecting map of `(Y, S, B₀)` and the restriction (`(k^*, r^*)` of Bredon, p. 161). -/
def tripleBraidMap₂ :
    cohomologyIn PUnit.{1} Y (h₀.trans h₁) M n →ₗ[R]
      cohomology PUnit.{1} Y S M (n + 1) × cohomologyIn PUnit.{1} Y h₀ M n :=
  (cohomologyInConnecting PUnit.{1} .rel (h₀.trans h₁) M n).hom.prod
    (tripleBraidRestrict h₀ h₁ M n).hom

/-- **The third map of the braid sequence**, `Ȟⁿ⁺¹(Y, S) × Ȟⁿ_Y(B, B₀) → Ȟⁿ⁺¹(Y, B)`,
`(p, h) ↦ j^* p − δ h` (`μ^* − δ^*` of Bredon, p. 161). -/
def tripleBraidMap₃ :
    cohomology PUnit.{1} Y S M (n + 1) × cohomologyIn PUnit.{1} Y h₀ M n →ₗ[R]
      cohomology PUnit.{1} Y B M (n + 1) :=
  (cohomologyMapOfSubset PUnit.{1} .rel h₁ M (n + 1)).hom.coprod
    (-(cohomologyInConnecting PUnit.{1} .rel h₀ M n).hom)

/-- **The left square of the braid**: `Ȟⁿ(Y, S) → Ȟⁿ(Y, B) → Ȟⁿ(Y, B₀)` is the restriction. -/
theorem tripleBraid_restrict_comp :
    cohomologyMapOfSubset PUnit.{1} .rel h₁ M n ≫ cohomologyMapOfSubset PUnit.{1} .rel h₀ M n =
      cohomologyMapOfSubset PUnit.{1} .rel (h₀.trans h₁) M n :=
  restrictMap_comp M n h₀ h₁ (h₀.trans h₁)

/-- **The middle square of the braid**: `Ȟⁿ(Y, B₀) → Ȟⁿ_Y(S, B₀) → Ȟⁿ_Y(B, B₀)` is the map of
the sequence of `(Y, B, B₀)`. -/
theorem tripleBraid_toIn_restrict :
    cohomologyToIn PUnit.{1} .rel (h₀.trans h₁) M n ≫ tripleBraidRestrict h₀ h₁ M n =
      cohomologyToIn PUnit.{1} .rel h₀ M n := by
  have e := cohomologyMap_comp_cohomologyToIn (G := PUnit.{1}) (k := .rel) (M := M) (n := n)
    continuous_id (fun _ _ => rfl) (hBA := h₀) (hBA' := h₀.trans h₁) (h₁ : B ⊆ id ⁻¹' S)
    (subset_rfl : B₀ ⊆ id ⁻¹' B₀)
  rw [cohomologyMap_eq_id .rel M n _ _ rfl, Category.id_comp] at e
  exact e.symm

/-- **The right square of the braid**: the connecting map of `(Y, S, B₀)` followed by the
restriction to `(Y, B)` is the restriction `r` followed by the connecting map of `(Y, B, B₀)`. -/
theorem tripleBraid_connecting_restrict :
    cohomologyInConnecting PUnit.{1} .rel (h₀.trans h₁) M n ≫
        cohomologyMapOfSubset PUnit.{1} .rel h₁ M (n + 1) =
      tripleBraidRestrict h₀ h₁ M n ≫ cohomologyInConnecting PUnit.{1} .rel h₀ M n := by
  rw [← cohomologyMap_id_eq_restrict]
  exact (cohomologyInMap_comp_cohomologyInConnecting (G := PUnit.{1}) (k := .rel) (M := M)
    (n := n) continuous_id (fun _ _ => rfl) (hBA := h₀) (hBA' := h₀.trans h₁)
    (h₁ : B ⊆ id ⁻¹' S) (subset_rfl : B₀ ⊆ id ⁻¹' B₀)).symm

/-- **The braid sequence of a triple, exactness at `Ȟⁿ_Y(S, B₀)`** (Bredon, p. 161, the Smith–Gysin
sequence (10.6) before the replacements): `Ȟⁿ(Y, B) → Ȟⁿ_Y(S, B₀) → Ȟⁿ⁺¹(Y, S) × Ȟⁿ_Y(B, B₀)` is
exact. -/
theorem exact_tripleBraid₁ :
    Function.Exact (tripleBraidMap₁ h₀ h₁ M n).hom (tripleBraidMap₂ h₀ h₁ M n) := by
  refine braid_exact₁ (exact_cohomologyToIn_connecting PUnit.{1} .rel (h₀.trans h₁) M n)
    (exact_cohomologyMapOfSubset_cohomologyToIn PUnit.{1} .rel h₀ M n)
    (congrArg ModuleCat.Hom.hom (tripleBraid_toIn_restrict h₀ h₁ M n).symm)

/-- **The braid sequence of a triple, exactness at `Ȟⁿ⁺¹(Y, S) × Ȟⁿ_Y(B, B₀)`**:
`Ȟⁿ_Y(S, B₀) → Ȟⁿ⁺¹(Y, S) × Ȟⁿ_Y(B, B₀) → Ȟⁿ⁺¹(Y, B)` is exact. -/
theorem exact_tripleBraid₂ :
    Function.Exact (tripleBraidMap₂ h₀ h₁ M n) (tripleBraidMap₃ h₀ h₁ M n) := by
  refine braid_exact₂ (exact_cohomologyToIn_connecting PUnit.{1} .rel (h₀.trans h₁) M n)
    (exact_connecting_cohomologyMapOfSubset PUnit.{1} .rel (h₀.trans h₁) M n)
    (exact_cohomologyToIn_connecting PUnit.{1} .rel h₀ M n)
    (exact_connecting_cohomologyMapOfSubset PUnit.{1} .rel h₀ M n)
    (congrArg ModuleCat.Hom.hom (tripleBraid_toIn_restrict h₀ h₁ M n).symm)
    (congrArg ModuleCat.Hom.hom (tripleBraid_connecting_restrict h₀ h₁ M n))
    (congrArg ModuleCat.Hom.hom (tripleBraid_restrict_comp h₀ h₁ M (n + 1)).symm)

/-- **The braid sequence of a triple, exactness at `Ȟⁿ⁺¹(Y, B)`**:
`Ȟⁿ⁺¹(Y, S) × Ȟⁿ_Y(B, B₀) → Ȟⁿ⁺¹(Y, B) → Ȟⁿ⁺¹_Y(S, B₀)` is exact. -/
theorem exact_tripleBraid₃ :
    Function.Exact (tripleBraidMap₃ h₀ h₁ M n) (tripleBraidMap₁ h₀ h₁ M (n + 1)).hom := by
  refine braid_exact₃ (exact_cohomologyMapOfSubset_cohomologyToIn PUnit.{1} .rel
    (h₀.trans h₁) M (n + 1)) (exact_connecting_cohomologyMapOfSubset PUnit.{1} .rel h₀ M n)
    (congrArg ModuleCat.Hom.hom (tripleBraid_restrict_comp h₀ h₁ M (n + 1)).symm)

/-- **The triangle of the braid through `Ȟⁿ_Y(S, B)`** (Figure III-3): the map of the sequence of
the triple `(Y, S, B)` followed by the map `Ȟⁿ_Y(S, B) → Ȟⁿ_Y(S, B₀)` of the identity is the
first map of the braid sequence. -/
theorem tripleBraid_triangle :
    cohomologyToIn PUnit.{1} .rel h₁ M n ≫
        cohomologyInMap (G := PUnit.{1}) .rel M n continuous_id (fun _ _ => rfl)
          (h₀.trans h₁) h₁ (subset_rfl : S ⊆ id ⁻¹' S) (h₀ : B₀ ⊆ id ⁻¹' B) =
      tripleBraidMap₁ h₀ h₁ M n := by
  have e := cohomologyMap_comp_cohomologyToIn (G := PUnit.{1}) (k := .rel) (M := M) (n := n)
    continuous_id (fun _ _ => rfl) (hBA := h₀.trans h₁) (hBA' := h₁)
    (subset_rfl : S ⊆ id ⁻¹' S) (h₀ : B₀ ⊆ id ⁻¹' B)
  rw [← e, cohomologyMap_id_eq_restrict]

/-- **The connecting maps of the braid** (Figure III-3): the connecting map of the triple
`(Y, S, B)` is the map `Ȟⁿ_Y(S, B) → Ȟⁿ_Y(S, B₀)` of the identity followed by the connecting map
of `(Y, S, B₀)`. -/
theorem tripleBraid_connecting :
    cohomologyInMap (G := PUnit.{1}) .rel M n continuous_id (fun _ _ => rfl) (h₀.trans h₁) h₁
        (subset_rfl : S ⊆ id ⁻¹' S) (h₀ : B₀ ⊆ id ⁻¹' B) ≫
      cohomologyInConnecting PUnit.{1} .rel (h₀.trans h₁) M n =
    cohomologyInConnecting PUnit.{1} .rel h₁ M n := by
  rw [cohomologyInMap_comp_cohomologyInConnecting, cohomologyMap_eq_id .rel M (n + 1) _ _ rfl,
    Category.comp_id]

end Braid

end Cech

end TopComb
