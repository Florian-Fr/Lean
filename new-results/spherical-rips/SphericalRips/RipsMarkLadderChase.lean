import SphericalRips.RipsMarkLadderAlg

/-!
# The degree chases of `thm:marked` in homology

Manuscript, Section `sec:s2hom` (Theorem `thm:marked`, Proposition `prop:Wpmodels`). Fix a `K`-space
`T` with a `C₃`-fixed point `t₀`, so that the triangle map `A → M = SO(3) ×_K T` and the model
`W = M ∪^h_A Q₃` (`Wmodel`) are defined. A *ladder square* for a space `B` (`IsLadderSq`) is a
homological pushout square (module `RipsMarkLadderAlg`)

```
A --tri--> M
|forget    |g
Q₃ --w---> B
```

from degree `0`. The model `W` is one (`isLadderSq_wmodel`), and:

* `isLadderSq_base` (the case `p = 5`): a map of pairs `Λ : (M, M⁰) → (B, B⁰)` inducing
  isomorphisms on relative homology, a map `a : A → M⁰` over the triangle map and a map
  `q : Q₃ → B⁰`, both homology isomorphisms, with `Λ ∘ a ≃ q ∘ forget` in `B⁰`, give a ladder
  square for `B`;
* `isLadderSq_step` (the passage `p - 2 → p`): from a ladder square for `B` over `T`, a map of
  pairs `Λ' : (M', M'⁰) → (B', B'⁰)` with relative isomorphisms, homology isomorphisms
  `m : M → M'⁰` (over the triangle maps) and `b : B → B'⁰` with `Λ' ∘ m ≃ b ∘ Λ` in `B'⁰`, give a
  ladder square for `B'` over `T'`;
* `nonempty_iso_wmodel`: a ladder square for `B` gives `H_k(B) ≅ H_k(W)` for every `k ≥ 3`, because
  `H_k(A) → H_k(Q₃)` is injective for `k ≥ 2` (`injective_forgetApex`: `H₂(A) = 0`, degree `±4`
  on `H₃ ≅ ℤ`, `H_{≥4}(A) = 0`);
* `surjective_w_three`: if `T` has the homology of `S^m`, `m ≥ 5`, then `w_* : H₃(Q₃) → H₃(B)` is
  onto (used for the regular-tetrahedron class at `r₇`).
-/

noncomputable section

set_option linter.unusedSectionVars false

open CategoryTheory CategoryTheory.Limits Topology

namespace SphericalRips.MarkLadder

open SphericalRips.ModelHom

/-! ### Congruence of homological pushout squares -/

theorem IsPushSq.congr {A M Q B : ℕ → ModuleCat.{0} ℤ} {k₀ : ℕ} {u u' : ∀ k, A k ⟶ M k}
    {v v' : ∀ k, A k ⟶ Q k} {g g' : ∀ k, M k ⟶ B k} {w w' : ∀ k, Q k ⟶ B k}
    (S : IsPushSq k₀ u v g w) (hu : ∀ k, u k = u' k) (hv : ∀ k, v k = v' k)
    (hg : ∀ k, g k = g' k) (hw : ∀ k, w k = w' k) : IsPushSq k₀ u' v' g' w' := by
  obtain rfl : u = u' := funext hu
  obtain rfl : v = v' := funext hv
  obtain rfl : g = g' := funext hg
  obtain rfl : w = w' := funext hw
  exact S

/-- A homological pushout from degree `k₀` is one from every degree `k₁ ≥ k₀`. -/
theorem IsPushSq.mono {A M Q B : ℕ → ModuleCat.{0} ℤ} {k₀ k₁ : ℕ} {u : ∀ k, A k ⟶ M k}
    {v : ∀ k, A k ⟶ Q k} {g : ∀ k, M k ⟶ B k} {w : ∀ k, Q k ⟶ B k}
    (S : IsPushSq k₀ u v g w) (h : k₀ ≤ k₁) : IsPushSq k₁ u v g w :=
  ⟨S.comm, S.exact, fun k hk => S.surj k (h.trans hk)⟩

/-! ### `H_k(A) → H_k(Q₃)` is injective for `k ≥ 2` -/

theorem injective_forgetApex_three : Function.Injective (hs (TopCat.ofHom forgetApex) 3).hom := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro a ha
  obtain ⟨s, hs4, hsg⟩ := forgetApex_HThree
  obtain ⟨c, rfl⟩ := eq_zsmul_genA a
  rw [map_zsmul] at ha
  change c • (hs (TopCat.ofHom forgetApex) 3) genA = 0 at ha
  rw [hsg, smul_smul] at ha
  have := genQ_zsmul_eq_zero ha
  rw [mul_eq_zero] at this
  rcases this with rfl | h
  · exact zero_smul _ _
  · rcases hs4 with rfl | rfl <;> norm_num at h

/-- **`H_k(A) → H_k(Q₃)` is injective for `k ≥ 2`.** -/
theorem injective_forgetApex {k : ℕ} (hk : 2 ≤ k) :
    Function.Injective (hs (TopCat.ofHom forgetApex) k).hom := by
  rcases (show k = 2 ∨ k = 3 ∨ 4 ≤ k by omega) with rfl | rfl | h4
  · exact fun a b _ => (ModuleCat.subsingleton_of_isZero isZero_A_two).elim a b
  · exact injective_forgetApex_three
  · exact fun a b _ => (ModuleCat.subsingleton_of_isZero (isZero_A_of_four_le h4)).elim a b

/-! ### Ladder squares -/

section Ladder

variable {T : Type} [TopologicalSpace T] [MulAction K T] [ContinuousSMul K T] (t₀ : T)
  (h₀ : ∀ c ∈ C3, c • t₀ = t₀)

/-- **A ladder square for `B`**: the square `A → M = SO(3) ×_K T` (triangle map),
`A → Q₃` (forgetting the marked apex), `g : M → B`, `w : Q₃ → B` is a homological pushout from
degree `2`. -/
def IsLadderSq (B : Type) [TopologicalSpace B] (g : C(Bun T, B)) (w : C(Q3, B)) : Prop :=
  IsPushSq 2 (fun k => hs (TopCat.ofHom (triangleMap t₀ h₀)) k)
    (fun k => hs (TopCat.ofHom forgetApex) k) (fun k => hs (TopCat.ofHom g) k)
    (fun k => hs (TopCat.ofHom w) k)

/-- **The model `W = M ∪^h_A Q₃` is a ladder square** (its Mayer–Vietoris sequence). -/
theorem isLadderSq_wmodel :
    IsLadderSq t₀ h₀ (Wmodel T t₀ h₀) (DMC.ofMMap (triangleMap t₀ h₀) forgetApex)
      (DMC.ofQMap (triangleMap t₀ h₀) forgetApex) :=
  (isPushSq_dmc _ _).mono (Nat.zero_le 2)

/-- **`H_k(B) ≅ H_k(W)` for `k ≥ 3`** for a ladder square for `B` (Theorem `thm:marked` in
homology). -/
theorem nonempty_iso_wmodel {B : Type} [TopologicalSpace B] {g : C(Bun T, B)} {w : C(Q3, B)}
    (h : IsLadderSq t₀ h₀ B g w) {k : ℕ} (hk : 3 ≤ k) :
    Nonempty (HS (TopCat.of B) k ≅ HS (TopCat.of (Wmodel T t₀ h₀)) k) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  exact IsPushSq.nonempty_iso h (isLadderSq_wmodel t₀ h₀) (show 2 ≤ j by omega)
    (jointInj_of_right _ (injective_forgetApex (by omega)))

/-- **`w_* : H₃(Q₃) → H₃(B)` is onto** when `T` has the homology of `S^m` with `m ≥ 5` (so that
`H₃(M) = 0` and `H₂(A) = 0`). -/
theorem surjective_w_three {B : Type} [TopologicalSpace B] {g : C(Bun T, B)} {w : C(Q3, B)}
    (h : IsLadderSq t₀ h₀ B g w) {m : ℕ} (hT : HasSphereHomology T m) (hm : 5 ≤ m) :
    Function.Surjective (hs (TopCat.ofHom w) 3).hom := by
  intro z
  obtain ⟨x, y, hxy⟩ := h.surj 2 le_rfl (jointInj_of_isZero _ _ isZero_A_two) z
  have hM : IsZero (HS (TopCat.of (Bun T)) 3) :=
    Bun.isZero_bun hT (by omega) (by norm_num) (by norm_num) (by omega) (by omega)
  rw [(ModuleCat.subsingleton_of_isZero hM).elim x 0, map_zero, zero_add] at hxy
  exact ⟨y, hxy⟩

/-- The inclusion of a subset as a continuous map. -/
def valMap {X : Type} [TopologicalSpace X] (S : Set X) : C(S, X) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- The restriction of a continuous map `Λ` with `Λ(S) ⊆ S'`. -/
def resMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (Λ : C(X, Y)) {S : Set X}
    {S' : Set Y} (hΛ : Set.MapsTo Λ S S') : C(S, S') :=
  ⟨hΛ.restrict, Λ.continuous.restrict hΛ⟩

/-- The map of pairs `(X, S) → (Y, S')` induced by `Λ`. -/
abbrev pairMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (Λ : C(X, Y)) {S : Set X}
    {S' : Set Y} (hΛ : Set.MapsTo Λ S S') :
    TopPair.ofSubset (X := TopCat.of X) S ⟶ TopPair.ofSubset (X := TopCat.of Y) S' :=
  TopPair.ofSubsetMap (TopCat.ofHom Λ) hΛ

/-- The Barratt–Whitehead square of `pairMap Λ hΛ` in terms of continuous maps. -/
theorem isPushSq_pairMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (Λ : C(X, Y))
    {S : Set X} {S' : Set Y} (hΛ : Set.MapsTo Λ S S')
    (hrel : ∀ k, IsIso (rl (pairMap Λ hΛ) k)) :
    IsPushSq 0 (fun k => hs (TopCat.ofHom (valMap S)) k)
      (fun k => hs (TopCat.ofHom (resMap Λ hΛ)) k)
      (fun k => hs (TopCat.ofHom Λ) k) (fun k => hs (TopCat.ofHom (valMap S')) k) :=
  isPushSq_pair (pairMap Λ hΛ) hrel

theorem hs_apply_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (a : C(X, Y)) (b : C(Y, Z)) (k : ℕ) (x : HS (TopCat.of X) k) :
    (hs (TopCat.ofHom b) k).hom ((hs (TopCat.ofHom a) k).hom x) =
      (hs (TopCat.ofHom (b.comp a)) k).hom x := by
  rw [← hs_comp]; rfl

theorem hs_apply_of_homotopic {X Y Z W : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [TopologicalSpace W] {a : C(X, Y)} {b : C(Y, W)} {c : C(X, Z)}
    {d : C(Z, W)} (h : (b.comp a).Homotopic (d.comp c)) (k : ℕ) (x : HS (TopCat.of X) k) :
    (hs (TopCat.ofHom b) k).hom ((hs (TopCat.ofHom a) k).hom x) =
      (hs (TopCat.ofHom d) k).hom ((hs (TopCat.ofHom c) k).hom x) := by
  rw [hs_apply_comp, hs_apply_comp, hs_eq_of_homotopic h]

/-- **The base ladder (`p = 5`).** -/
theorem isLadderSq_base {B : Type} [TopologicalSpace B] {M0 : Set (Bun T)} {B0 : Set B}
    (Λ : C(Bun T, B)) (hΛ : Set.MapsTo Λ M0 B0) (hrel : ∀ k, IsIso (rl (pairMap Λ hΛ) k))
    (a : C(Amark, M0)) (ha : ∀ k, Function.Bijective (hs (TopCat.ofHom a) k).hom)
    (hta : (valMap M0).comp a = triangleMap t₀ h₀)
    (q : C(Q3, B0)) (hq : ∀ k, Function.Bijective (hs (TopCat.ofHom q) k).hom)
    (hsq : ((resMap Λ hΛ).comp a).Homotopic (q.comp forgetApex)) :
    IsLadderSq t₀ h₀ B Λ ((valMap B0).comp q) := by
  refine (((isPushSq_pairMap Λ hΛ hrel).mono (Nat.zero_le 2)).precomp
    (fun k => hs (TopCat.ofHom a) k)
    (fun k => hs (TopCat.ofHom q) k) (fun k => hs (TopCat.ofHom forgetApex) k) ha hq
    fun k x => (hs_apply_of_homotopic hsq k x).symm).congr (fun k => ?_) (fun _ => rfl)
    (fun _ => rfl) (fun k => hs_comp _ _ k)
  rw [hs_comp, hta]

/-- **The inductive step of the ladder (`p - 2 → p`).** -/
theorem isLadderSq_step {B : Type} [TopologicalSpace B] {g : C(Bun T, B)} {w : C(Q3, B)}
    (h : IsLadderSq t₀ h₀ B g w) {T' : Type} [TopologicalSpace T'] [MulAction K T']
    [ContinuousSMul K T'] (t₀' : T') (h₀' : ∀ c ∈ C3, c • t₀' = t₀') {B' : Type}
    [TopologicalSpace B'] {M0 : Set (Bun T')} {B0 : Set B'} (Λ : C(Bun T', B'))
    (hΛ : Set.MapsTo Λ M0 B0) (hrel : ∀ k, IsIso (rl (pairMap Λ hΛ) k))
    (m : C(Bun T, M0)) (hm : ∀ k, Function.Bijective (hs (TopCat.ofHom m) k).hom)
    (htm : ((valMap M0).comp m).comp (triangleMap t₀ h₀) = triangleMap t₀' h₀')
    (b : C(B, B0)) (hb : ∀ k, Function.Bijective (hs (TopCat.ofHom b) k).hom)
    (hsq : ((resMap Λ hΛ).comp m).Homotopic (b.comp g)) :
    IsLadderSq t₀' h₀' B' Λ ((valMap B0).comp (b.comp w)) := by
  have S₂ := ((isPushSq_pairMap Λ hΛ hrel).mono (Nat.zero_le 2)).precomp
    (fun k => hs (TopCat.ofHom m) k)
    (fun k => hs (TopCat.ofHom b) k) (fun k => hs (TopCat.ofHom g) k) hm hb
    fun k x => (hs_apply_of_homotopic hsq k x).symm
  refine (IsPushSq.paste h S₂ fun k hk => injective_forgetApex hk).congr (fun k => ?_)
    (fun _ => rfl) (fun _ => rfl) (fun k => ?_)
  · rw [hs_comp, hs_comp, ← htm]
  · rw [hs_comp, hs_comp]

end Ladder

end SphericalRips.MarkLadder
