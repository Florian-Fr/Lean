import SphericalRips.RipsModelHomW

/-!
# Homological pushout squares and the Barratt–Whitehead ladder

Manuscript, Section `sec:s2hom` (proof of Theorem `thm:marked` in homology and of Proposition
`prop:Wpmodels`). A commutative square of graded `ℤ`-modules

```
A_k --u--> M_k
 |v         |g
Q_k --w--> B_k
```

is a *homological pushout from degree `k₀`* (`IsPushSq`) if it satisfies the exactness properties
of a Mayer–Vietoris sequence `⋯ → A_k → M_k ⊕ Q_k → B_k → A_{k-1} → ⋯` that do not mention the
connecting map:

* `comm`: `g ∘ u = w ∘ v`;
* `exact`: `g x + w y = 0` implies `(x, -y) = (u a, v a)` for some `a`;
* `surj`: for `k ≥ k₀`, if `(u, v)` is injective on `A_k`, then `M_{k+1} ⊕ Q_{k+1} → B_{k+1}` is
  onto.

Sources of such squares:

* `isPushSq_dmc`: the double mapping cylinder `W = M ∪^h_A Q` (Mayer–Vietoris, `k₀ = 0`);
* `isPushSq_pair`: a map of pairs `(X, A) → (X', A')` inducing isomorphisms on relative homology
  gives the square `A → X, A → A', X → X', A' → X'` (the Barratt–Whitehead ladder, `k₀ = 0`).

Operations: `IsPushSq.precomp` (replace the corners `A`, `Q` along bijections, compatibly with a
square commuting on homology) and `IsPushSq.paste` (paste two squares side by side, given that the
left vertical map is injective from degree `k₀` on).

The comparison `IsPushSq.nonempty_iso`: two homological pushouts of the same `M ← A → Q` have
isomorphic `B_{k+1}` whenever `(u, v)` is injective on `A_k` (both are the cokernel of
`a ↦ (u a, -v a)`). This is how `H_k(Y^{(p)})` is matched with `H_k(W_p)`: no map between the two
spaces is needed.
-/

noncomputable section

set_option linter.unusedSectionVars false

open CategoryTheory CategoryTheory.Limits Topology

namespace SphericalRips.MarkLadder

open SphericalRips.ModelHom

/-! ### Cokernel presentations of abelian groups -/

section Coker

variable {A M Q B B' : Type*} [AddCommGroup A] [AddCommGroup M] [AddCommGroup Q]
  [AddCommGroup B] [AddCommGroup B']

/-- The map `M × Q → B`, `(x, y) ↦ g x + w y`. -/
def sumMap (g : M →+ B) (w : Q →+ B) : M × Q →+ B := AddMonoidHom.coprod g w

theorem sumMap_apply (g : M →+ B) (w : Q →+ B) (p : M × Q) : sumMap g w p = g p.1 + w p.2 :=
  rfl

/-- The kernel of `(x, y) ↦ g x + w y` is `{(u a, -v a)}`, given `comm` and `exact`. -/
theorem mem_ker_sumMap_iff {u : A →+ M} {v : A →+ Q} {g : M →+ B} {w : Q →+ B}
    (hc : ∀ a, g (u a) = w (v a)) (he : ∀ x y, g x + w y = 0 → ∃ a, u a = x ∧ v a = -y)
    (p : M × Q) : p ∈ (sumMap g w).ker ↔ ∃ a, u a = p.1 ∧ v a = -p.2 := by
  rw [AddMonoidHom.mem_ker, sumMap_apply]
  refine ⟨he p.1 p.2, ?_⟩
  rintro ⟨a, h1, h2⟩
  rw [← h1, hc, h2, map_neg, neg_add_cancel]

/-- **Comparison of two cokernel presentations.** If `B` and `B'` are both quotients of `M × Q`
by the image of `a ↦ (u a, -v a)` (through `(g, w)` and `(g', w')`), then `B ≃+ B'`. -/
def equivOfPresentations {u : A →+ M} {v : A →+ Q} {g : M →+ B} {w : Q →+ B} {g' : M →+ B'}
    {w' : Q →+ B'} (hc : ∀ a, g (u a) = w (v a)) (he : ∀ x y, g x + w y = 0 →
      ∃ a, u a = x ∧ v a = -y) (hs : Function.Surjective (sumMap g w))
    (hc' : ∀ a, g' (u a) = w' (v a)) (he' : ∀ x y, g' x + w' y = 0 → ∃ a, u a = x ∧ v a = -y)
    (hs' : Function.Surjective (sumMap g' w')) : B ≃+ B' :=
  (QuotientAddGroup.quotientKerEquivOfSurjective _ hs).symm.trans
    ((QuotientAddGroup.quotientAddEquivOfEq (AddSubgroup.ext fun p => by
        rw [mem_ker_sumMap_iff hc he, mem_ker_sumMap_iff hc' he'])).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective _ hs'))

end Coker

/-! ### Homological pushout squares -/

section Sq

variable {A M Q B : ℕ → ModuleCat.{0} ℤ}

/-- `(u, v)` is jointly injective on `A`. -/
def JointInj {A' M' Q' : ModuleCat.{0} ℤ} (u : A' ⟶ M') (v : A' ⟶ Q') : Prop :=
  ∀ a, u.hom a = 0 → v.hom a = 0 → a = 0

theorem jointInj_of_right {A' M' Q' : ModuleCat.{0} ℤ} (u : A' ⟶ M') {v : A' ⟶ Q'}
    (hv : Function.Injective v.hom) : JointInj u v :=
  fun _ _ h => hv (h.trans (map_zero v.hom).symm)

theorem jointInj_of_isZero {A' M' Q' : ModuleCat.{0} ℤ} (u : A' ⟶ M') (v : A' ⟶ Q')
    (h : IsZero A') : JointInj u v :=
  fun _ _ _ => (ModuleCat.subsingleton_of_isZero h).elim _ _

/-- **Homological pushout squares from degree `k₀`**: the properties of the Mayer–Vietoris sequence
`⋯ → A_k → M_k ⊕ Q_k → B_k → A_{k-1} → ⋯` that do not mention the connecting map. -/
structure IsPushSq (k₀ : ℕ) (u : ∀ k, A k ⟶ M k) (v : ∀ k, A k ⟶ Q k) (g : ∀ k, M k ⟶ B k)
    (w : ∀ k, Q k ⟶ B k) : Prop where
  comm : ∀ k a, (g k).hom ((u k).hom a) = (w k).hom ((v k).hom a)
  exact : ∀ k x y, (g k).hom x + (w k).hom y = 0 → ∃ a, (u k).hom a = x ∧ (v k).hom a = -y
  surj : ∀ k, k₀ ≤ k → JointInj (u k) (v k) →
    ∀ z, ∃ x y, (g (k + 1)).hom x + (w (k + 1)).hom y = z

variable {k₀ : ℕ} {u : ∀ k, A k ⟶ M k} {v : ∀ k, A k ⟶ Q k} {g : ∀ k, M k ⟶ B k}
  {w : ∀ k, Q k ⟶ B k}

/-- In a homological pushout, injectivity of `v` on `A_k` gives injectivity of `g` on `M_k`. -/
theorem IsPushSq.injective_g (S : IsPushSq k₀ u v g w) (k : ℕ)
    (hv : Function.Injective (v k).hom) : Function.Injective (g k).hom := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  obtain ⟨a, ha, hva⟩ := S.exact k x 0 (by rw [hx, map_zero, add_zero])
  rw [neg_zero, ← map_zero (v k).hom] at hva
  rw [← ha, hv hva, map_zero]

/-- **Comparison of homological pushouts of the same diagram `M ← A → Q`**: if `(u, v)` is
injective on `A_k` (`k ≥ k₀`), then `B_{k+1} ≅ B'_{k+1}`. -/
theorem IsPushSq.nonempty_iso {B' : ℕ → ModuleCat.{0} ℤ} {g' : ∀ k, M k ⟶ B' k}
    {w' : ∀ k, Q k ⟶ B' k} (S : IsPushSq k₀ u v g w) (S' : IsPushSq k₀ u v g' w') {k : ℕ}
    (hk : k₀ ≤ k) (hinj : JointInj (u k) (v k)) : Nonempty (B (k + 1) ≅ B' (k + 1)) := by
  have hs : Function.Surjective (sumMap (g (k + 1)).hom.toAddMonoidHom
      (w (k + 1)).hom.toAddMonoidHom) := fun z => by
    obtain ⟨x, y, h⟩ := S.surj k hk hinj z
    exact ⟨(x, y), h⟩
  have hs' : Function.Surjective (sumMap (g' (k + 1)).hom.toAddMonoidHom
      (w' (k + 1)).hom.toAddMonoidHom) := fun z => by
    obtain ⟨x, y, h⟩ := S'.surj k hk hinj z
    exact ⟨(x, y), h⟩
  exact ⟨(equivOfPresentations (u := (u (k + 1)).hom.toAddMonoidHom)
    (v := (v (k + 1)).hom.toAddMonoidHom) (S.comm (k + 1)) (S.exact (k + 1)) hs
    (S'.comm (k + 1)) (S'.exact (k + 1)) hs').toIntLinearEquiv.toModuleIso⟩

/-- **Replacing the corners `A` and `Q`** of a homological pushout along bijections `φ : A' → A`,
`ψ : Q' → Q`, with a new map `v' : A' → Q'` making the square `ψ ∘ v' = v ∘ φ` commute. -/
theorem IsPushSq.precomp {A' Q' : ℕ → ModuleCat.{0} ℤ} (S : IsPushSq k₀ u v g w)
    (φ : ∀ k, A' k ⟶ A k) (ψ : ∀ k, Q' k ⟶ Q k) (v' : ∀ k, A' k ⟶ Q' k)
    (hφ : ∀ k, Function.Bijective (φ k).hom) (hψ : ∀ k, Function.Bijective (ψ k).hom)
    (hsq : ∀ k a, (ψ k).hom ((v' k).hom a) = (v k).hom ((φ k).hom a)) :
    IsPushSq k₀ (fun k => φ k ≫ u k) v' g (fun k => ψ k ≫ w k) where
  comm k a := by
    change (g k).hom ((u k).hom ((φ k).hom a)) = (w k).hom ((ψ k).hom ((v' k).hom a))
    rw [hsq, S.comm]
  exact k x y h := by
    obtain ⟨a, ha, hva⟩ := S.exact k x ((ψ k).hom y) h
    obtain ⟨a', rfl⟩ := (hφ k).2 a
    refine ⟨a', ha, (hψ k).1 ?_⟩
    rw [hsq, hva, map_neg]
  surj k hk hinj z := by
    have hinj' : JointInj (u k) (v k) := by
      intro a h1 h2
      obtain ⟨a', rfl⟩ := (hφ k).2 a
      have h2' : (ψ k).hom ((v' k).hom a') = (ψ k).hom 0 := by rw [hsq, h2, map_zero]
      rw [hinj a' h1 ((hψ k).1 h2'), map_zero]
    obtain ⟨x, y, h⟩ := S.surj k hk hinj' z
    obtain ⟨y', rfl⟩ := (hψ (k + 1)).2 y
    exact ⟨x, y', h⟩

/-- **Pasting two homological pushouts side by side**:

```
A --u--> M --g₁--> M'
|v       |g        |G
Q --w--> B --w₂--> B'
```

If the left square and the right square are homological pushouts from `k₀` and `v` is injective
in degrees `≥ k₀`, the outer rectangle is a homological pushout from `k₀`. -/
theorem IsPushSq.paste {M' B' : ℕ → ModuleCat.{0} ℤ} {g₁ : ∀ k, M k ⟶ M' k}
    {G : ∀ k, M' k ⟶ B' k} {w₂ : ∀ k, B k ⟶ B' k} (S₁ : IsPushSq k₀ u v g w)
    (S₂ : IsPushSq k₀ g₁ g G w₂) (hv : ∀ k, k₀ ≤ k → Function.Injective (v k).hom) :
    IsPushSq k₀ (fun k => u k ≫ g₁ k) v G (fun k => w k ≫ w₂ k) where
  comm k a := by
    change (G k).hom ((g₁ k).hom ((u k).hom a)) = (w₂ k).hom ((w k).hom ((v k).hom a))
    rw [S₂.comm, S₁.comm]
  exact k x y h := by
    obtain ⟨m, hm, hgm⟩ := S₂.exact k x ((w k).hom y) h
    obtain ⟨a, ha, hva⟩ := S₁.exact k m y (by rw [hgm, neg_add_cancel])
    exact ⟨a, by change (g₁ k).hom ((u k).hom a) = x; rw [ha, hm], hva⟩
  surj k hk _ z := by
    have hinj : JointInj (g₁ k) (g k) :=
      fun m _ h => S₁.injective_g k (hv k hk) (h.trans (map_zero _).symm)
    obtain ⟨x, b, rfl⟩ := S₂.surj k hk hinj z
    have hinj₁ : JointInj (u k) (v k) := jointInj_of_right _ (hv k hk)
    obtain ⟨m, y, rfl⟩ := S₁.surj k hk hinj₁ b
    refine ⟨x + (g₁ (k + 1)).hom m, y, ?_⟩
    change (G (k + 1)).hom (x + (g₁ (k + 1)).hom m) + (w₂ (k + 1)).hom ((w (k + 1)).hom y) = _
    simp only [map_add, S₂.comm]
    abel

end Sq

/-! ### The double mapping cylinder -/

section DMC

variable {A M Q : Type} [TopologicalSpace A] [TopologicalSpace M] [TopologicalSpace Q]
  (f : C(A, M)) (g : C(A, Q))

theorem comp_hom_apply {X Y Z : ModuleCat.{0} ℤ} (a : X ⟶ Y) (b : Y ⟶ Z) (x : X) :
    (a ≫ b).hom x = b.hom (a.hom x) := rfl

theorem DMC.β_apply (k : ℕ) (p : ↑(HS (TopCat.of M) k ⊞ HS (TopCat.of Q) k)) :
    (DMC.β f g k).hom p = (hs (TopCat.ofHom (DMC.ofMMap f g)) k).hom
        ((biprod.fst : HS (TopCat.of M) k ⊞ HS (TopCat.of Q) k ⟶ _).hom p) +
      (hs (TopCat.ofHom (DMC.ofQMap f g)) k).hom
        ((biprod.snd : HS (TopCat.of M) k ⊞ HS (TopCat.of Q) k ⟶ _).hom p) := by
  conv_lhs => rw [DMC.biprod_eq_add p]
  rw [map_add]
  rw [show (DMC.β f g k).hom ((biprod.inl : HS (TopCat.of M) k ⟶ _).hom
      ((biprod.fst : HS (TopCat.of M) k ⊞ HS (TopCat.of Q) k ⟶ _).hom p)) =
    (biprod.inl ≫ DMC.β f g k).hom
      ((biprod.fst : HS (TopCat.of M) k ⊞ HS (TopCat.of Q) k ⟶ _).hom p)
      from rfl,
    show (DMC.β f g k).hom ((biprod.inr : HS (TopCat.of Q) k ⟶ _).hom
      ((biprod.snd : HS (TopCat.of M) k ⊞ HS (TopCat.of Q) k ⟶ _).hom p)) =
    (biprod.inr ≫ DMC.β f g k).hom
      ((biprod.snd : HS (TopCat.of M) k ⊞ HS (TopCat.of Q) k ⟶ _).hom p)
      from rfl, DMC.inl_β, DMC.inr_β]

theorem DMC.β_inl_add_inr (k : ℕ) (x : HS (TopCat.of M) k) (y : HS (TopCat.of Q) k) :
    (DMC.β f g k).hom ((biprod.inl : _ ⟶ HS (TopCat.of M) k ⊞ HS (TopCat.of Q) k).hom x +
        (biprod.inr : _ ⟶ HS (TopCat.of M) k ⊞ HS (TopCat.of Q) k).hom y) =
      (hs (TopCat.ofHom (DMC.ofMMap f g)) k).hom x +
        (hs (TopCat.ofHom (DMC.ofQMap f g)) k).hom y := by
  simp only [DMC.β_apply, map_add, DMC.fst_inl, DMC.fst_inr, DMC.snd_inl, DMC.snd_inr,
    add_zero, zero_add, map_zero]

theorem DMC.α_apply_fst (k : ℕ) (a : HS (TopCat.of A) k) :
    (biprod.fst : HS (TopCat.of M) k ⊞ HS (TopCat.of Q) k ⟶ _).hom ((DMC.α f g k).hom a) =
      (hs (TopCat.ofHom f) k).hom a := by
  rw [← comp_hom_apply, DMC.α, biprod.lift_fst]

theorem DMC.α_apply_snd (k : ℕ) (a : HS (TopCat.of A) k) :
    (biprod.snd : HS (TopCat.of M) k ⊞ HS (TopCat.of Q) k ⟶ _).hom ((DMC.α f g k).hom a) =
      -(hs (TopCat.ofHom g) k).hom a := by
  rw [← comp_hom_apply, DMC.α, biprod.lift_snd]; rfl

/-- **The Mayer–Vietoris sequence of `W = M ∪^h_A Q` as a homological pushout.** -/
theorem isPushSq_dmc :
    IsPushSq 0 (fun k => hs (TopCat.ofHom f) k) (fun k => hs (TopCat.ofHom g) k)
      (fun k => hs (TopCat.ofHom (DMC.ofMMap f g)) k)
      (fun k => hs (TopCat.ofHom (DMC.ofQMap f g)) k) where
  comm k a := by
    have h := congrArg (fun φ => φ.hom a) (DMC.α_β f g k)
    simp only [comp_hom_apply] at h
    rw [DMC.β_apply, DMC.α_apply_fst, DMC.α_apply_snd, map_neg] at h
    exact (eq_of_sub_eq_zero ((sub_eq_add_neg _ _).trans h))
  exact k x y h := by
    obtain ⟨a, ha⟩ := (ShortComplex.moduleCat_exact_iff _).1 (DMC.exact₂ f g k)
      ((biprod.inl : _ ⟶ HS (TopCat.of M) k ⊞ HS (TopCat.of Q) k).hom x +
        (biprod.inr : _ ⟶ HS (TopCat.of M) k ⊞ HS (TopCat.of Q) k).hom y)
      (by change (DMC.β f g k).hom _ = 0; rw [DMC.β_inl_add_inr]; exact h)
    change (DMC.α f g k).hom a = _ at ha
    refine ⟨a, ?_, ?_⟩
    · have := congrArg (biprod.fst : HS (TopCat.of M) k ⊞ HS (TopCat.of Q) k ⟶ _).hom ha
      rwa [DMC.α_apply_fst, map_add, DMC.fst_inl, DMC.fst_inr, add_zero] at this
    · have := congrArg (biprod.snd : HS (TopCat.of M) k ⊞ HS (TopCat.of Q) k ⟶ _).hom ha
      rw [DMC.α_apply_snd, map_add, DMC.snd_inl, DMC.snd_inr, zero_add] at this
      rw [← this, neg_neg]
  surj k _ hinj z := by
    have hδ : (DMC.δ f g (k + 1) k rfl).hom z = 0 := by
      have h0 := congrArg (fun φ => φ.hom z) (DMC.δ_α f g (k + 1) k rfl)
      simp only [comp_hom_apply, ModuleCat.hom_zero, LinearMap.zero_apply] at h0
      refine hinj _ ?_ ?_
      · have := congrArg (biprod.fst : HS (TopCat.of M) k ⊞ HS (TopCat.of Q) k ⟶ _).hom h0
        rwa [DMC.α_apply_fst, map_zero] at this
      · have := congrArg (biprod.snd : HS (TopCat.of M) k ⊞ HS (TopCat.of Q) k ⟶ _).hom h0
        rw [DMC.α_apply_snd, map_zero] at this
        exact neg_eq_zero.1 this
    obtain ⟨p, hp⟩ := (ShortComplex.moduleCat_exact_iff _).1 (DMC.exact₃ f g (k + 1) k rfl) z hδ
    exact ⟨_, _, (DMC.β_apply f g (k + 1) p).symm.trans hp⟩

end DMC

/-! ### The Barratt–Whitehead ladder of a map of pairs -/

section Pair

/-- The map `H_k(X) → H_k(X, A)` of a pair. -/
abbrev pl (P : TopPair.{0}) (k : ℕ) : HS P.fst k ⟶ HP P k := P.singularHomologyπ Rz k

/-- The connecting map `H_{k+1}(X, A) → H_k(A)` of a pair. -/
abbrev dl (P : TopPair.{0}) (k : ℕ) : HP P (k + 1) ⟶ HS P.snd k :=
  P.singularHomologyδ Rz (k + 1) k

/-- The map on relative homology induced by a map of pairs. -/
abbrev rl {P P' : TopPair.{0}} (F : P ⟶ P') (k : ℕ) : HP P k ⟶ HP P' k :=
  TopPair.singularHomologyMap F Rz k

section El

variable (P : TopPair.{0})

theorem map_pl_apply (k : ℕ) (a : HS P.snd k) : (pl P k).hom ((hs P.map k).hom a) = 0 := by
  have h := congrArg (fun φ => φ.hom a) (P.homologyMap_comp_singularHomologyπ Rz k)
  exact h

theorem dl_map_apply (k : ℕ) (c : HP P (k + 1)) : (hs P.map k).hom ((dl P k).hom c) = 0 := by
  have h := congrArg (fun φ => φ.hom c) (P.singularHomologyδ_comp Rz (k + 1) k)
  exact h

theorem pl_dl_apply (k : ℕ) (x : HS P.fst (k + 1)) : (dl P k).hom ((pl P (k + 1)).hom x) = 0 := by
  have h := congrArg (fun φ => φ.hom x) (P.singularHomologyπ_comp_singularHomologyδ Rz (k + 1) k)
  exact h

theorem exists_of_pl (k : ℕ) (x : HS P.fst k) (hx : (pl P k).hom x = 0) :
    ∃ a : HS P.snd k, (hs P.map k).hom a = x :=
  (ShortComplex.moduleCat_exact_iff _).1 (P.singularHomology_exact_space Rz k) x hx

theorem exists_of_dl (k : ℕ) (c : HP P (k + 1)) (hc : (dl P k).hom c = 0) :
    ∃ x : HS P.fst (k + 1), (pl P (k + 1)).hom x = c :=
  (ShortComplex.moduleCat_exact_iff _).1 (P.singularHomology_exact_relative Rz (k + 1) k) c hc

theorem exists_of_map (k : ℕ) (a : HS P.snd k) (ha : (hs P.map k).hom a = 0) :
    ∃ c : HP P (k + 1), (dl P k).hom c = a :=
  (ShortComplex.moduleCat_exact_iff _).1 (P.singularHomology_exact_subspace Rz (k + 1) k) a ha

variable {P} {P' : TopPair.{0}} (F : P ⟶ P')

theorem nat_pl_apply (k : ℕ) (x : HS P.fst k) :
    (pl P' k).hom ((hs (TopPair.Hom.fst F) k).hom x) = (rl F k).hom ((pl P k).hom x) :=
  congrArg (fun φ => φ.hom x) (TopPair.singularHomologyπ_naturality F Rz k)

theorem nat_dl_apply (k : ℕ) (c : HP P (k + 1)) :
    (hs (TopPair.Hom.snd F) k).hom ((dl P k).hom c) = (dl P' k).hom ((rl F (k + 1)).hom c) :=
  congrArg (fun φ => φ.hom c) (TopPair.singularHomologyδ_naturality Rz F (k + 1) k)

theorem comm_pair_apply (k : ℕ) (a : HS P.snd k) :
    (hs (TopPair.Hom.fst F) k).hom ((hs P.map k).hom a) =
      (hs P'.map k).hom ((hs (TopPair.Hom.snd F) k).hom a) := by
  change (hs P.map k ≫ hs (TopPair.Hom.fst F) k).hom a =
    (hs (TopPair.Hom.snd F) k ≫ hs P'.map k).hom a
  rw [← SSet.homologyMap_comp, ← SSet.homologyMap_comp, ← Functor.map_comp,
    ← Functor.map_comp, TopPair.Hom.w]

end El

variable {P P' : TopPair.{0}} (F : P ⟶ P')

/-- **The Barratt–Whitehead ladder.** A map of pairs `F : (X, A) → (X', A')` inducing
isomorphisms on all relative homology groups gives the homological pushout square
`A → X, A → A', X → X', A' → X'` (from degree `0`): the exact sequence
`H_k(A) → H_k(X) ⊕ H_k(A') → H_k(X') → H_{k-1}(A)` in the form of `IsPushSq`. -/
theorem isPushSq_pair (hF : ∀ k, IsIso (rl F k)) :
    IsPushSq 0 (fun k => hs P.map k) (fun k => hs (TopPair.Hom.snd F) k)
      (fun k => hs (TopPair.Hom.fst F) k) (fun k => hs P'.map k) where
  comm k a := comm_pair_apply F k a
  exact k x y h := by
    have hbij := ConcreteCategory.bijective_of_isIso (rl F k)
    have hbij' := ConcreteCategory.bijective_of_isIso (rl F (k + 1))
    have hπ : (pl P k).hom x = 0 := by
      apply hbij.1
      change (rl F k).hom ((pl P k).hom x) = (rl F k).hom 0
      rw [map_zero, ← nat_pl_apply, eq_neg_of_add_eq_zero_left h, map_neg, map_pl_apply,
        neg_zero]
    obtain ⟨a₀, ha₀⟩ := exists_of_pl P k x hπ
    have hy : (hs P'.map k).hom ((hs (TopPair.Hom.snd F) k).hom a₀ + y) = 0 := by
      rw [map_add, ← comm_pair_apply, ha₀, h]
    obtain ⟨c', hc'⟩ := exists_of_map P' k _ hy
    obtain ⟨c, rfl⟩ := hbij'.2 c'
    refine ⟨a₀ - (dl P k).hom c, ?_, ?_⟩
    · rw [map_sub, dl_map_apply, sub_zero, ha₀]
    · rw [map_sub, nat_dl_apply, hc']
      abel
  surj k _ hinj z := by
    have hbij := ConcreteCategory.bijective_of_isIso (rl F (k + 1))
    obtain ⟨c, hc⟩ := hbij.2 ((pl P' (k + 1)).hom z)
    have hδ : (dl P k).hom c = 0 := by
      refine hinj _ (dl_map_apply P k c) ?_
      rw [nat_dl_apply]
      rw [hc, pl_dl_apply]
    obtain ⟨x, hx⟩ := exists_of_dl P k c hδ
    have hz : (pl P' (k + 1)).hom (z - (hs (TopPair.Hom.fst F) (k + 1)).hom x) = 0 := by
      rw [map_sub, nat_pl_apply, hx]
      change (pl P' (k + 1)).hom z - (rl F (k + 1)).hom c = 0
      rw [hc, sub_self]
    obtain ⟨y, hy⟩ := exists_of_pl P' (k + 1) _ hz
    refine ⟨x, y, ?_⟩
    rw [hy]
    abel

end Pair

end SphericalRips.MarkLadder
