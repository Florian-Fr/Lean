module

public import TopComb.Index.HomologyTests
public import TopComb.TransformationGroups.OrbitSpace

/-!
# Twisted products of free `ℤ/2`-spaces with spheres

Let `X` be a free `ℤ/2`-space and `Z` a `ℤ/2`-space with a second involution `T` that commutes with
the action (`TopComb.Z2.Twist`). The twisted product `X ×_{ℤ/2} Z` (`TopComb.Z2.TwistProd X T`) is
the quotient of `X × Z` by `(x, z) ∼ (-x, T z)`, with the involution `[x, z] ↦ [x, -z]`. For the
sphere `Sⁿ` with the antipodal action and the reflection `T = Z2.flipZero n` in the first coordinate
this is the space `X ×_{ℤ/2} Sⁿ_b` of C. Schultz, *Graph colorings, spaces of edges and spaces of
circuits*, Adv. Math. 221 (2009), 1733–1756, and of T. Matsushita, *Some examples of non-tidy
spaces*, Math. J. Okayama Univ. 59 (2017), 21–25, arXiv:1404.5848.

* `TopComb.Z2.HeightLE.succ_of_odd`: a free `ℤ/2`-space `Y` with an odd function `ψ : Y → ℝ` has
  height at most `k + 1` if some invariant neighbourhood of the zeros of `ψ` has height at most `k`;
* `TopComb.Z2.ht_twistProd_sphere` (Theorem 1.2 of arXiv:1404.5848):
  `ht (X ×_{ℤ/2} Sⁿ_b) = ht X + n`; the inequality `≥` (`TopComb.Z2.HeightGE.twistProd_sphere`) is
  Schultz's.

For `≥` the inclusion of `X ×_{ℤ/2} Sⁿ_b` as the equator of `X ×_{ℤ/2} Sⁿ⁺¹_b` is homotopic, over
the upper hemisphere, to an invariant map, so `TopComb.Z2.HeightGE.succ_of_homotopic_invariant`
applies. For `≤` the last coordinate is an odd function whose zeros have a neighbourhood with an
equivariant map to `X ×_{ℤ/2} Sⁿ_b`.
-/

@[expose] public section

noncomputable section

open Set Topology TopComb.Examples CategoryTheory MonoidalCategory TauCeti
open TopComb.Height TopComb.Height.DoubleCover

namespace TopComb.Z2

/-! ### A bound for the height from an odd function -/

section OddFunction

variable {W Y : Type} [TopologicalSpace W] [MulAction ℤˣ W] [T2Space W] [ContinuousConstSMul ℤˣ W]
  [IsCancelSMul ℤˣ W] [TopologicalSpace Y] [MulAction ℤˣ Y]

/-- A class that vanishes on `U` lifts to the cohomology relative to `U`. -/
theorem lifts_of_res_eq_zero {X : Type} [TopologicalSpace X] (U : Set X) {n : ℕ} (a : H X n)
    (h : TopCat.singularCohomologyMap (inc U) n a = 0) : lifts U a :=
  (ShortComplex.moduleCat_exact_iff _).mp ((pair U).singularCohomology_exact_space R F R n) a h

/-- If `a` vanishes on the open set `V` and `a^{n+1}` vanishes on the open set `U`, and `U` and `V`
cover the space, then `a^{n+2} = 0`. -/
theorem power_succ_eq_zero {X : Type} [TopologicalSpace X] (a : H X 1) (n : ℕ) {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hc : V ∪ U = univ) (hVa : res V a = 0)
    (hUa : TopCat.singularCohomologyMap (inc U) _ (power a n) = 0) : power a (n + 1) = 0 := by
  obtain ⟨x, hx⟩ := lift_one V a hVa
  obtain ⟨y, hy⟩ := lifts_of_res_eq_zero U (power a n) hUa
  have H := TopCat.singularCohomologyπ_singularRelativeCup (X := TopCat.of X) F (λ_ R).inv
    (λ_ R).hom V U (hV.preimage continuous_subtype_val) (hU.preimage continuous_subtype_val)
    1 (n + 1) (n + 1 + 1) (by omega) x y
  have hl : lifts (V ∪ U) (power a (n + 1)) := ⟨_, H.trans (congrArg₂ (fun a b =>
    (TopCat.of X).singularCup F (λ_ R).inv (λ_ R).hom 1 (n + 1) (n + 1 + 1) (by omega) a b) hx hy)⟩
  rw [hc] at hl
  obtain ⟨z, hz⟩ := hl
  rw [← hz]
  exact ConcreteCategory.congr_hom (TopPair.singularCohomologyπ_ofSubset_univ _ _) z

/-- **A bound for the height.** Let `ψ` be an odd real function on the free `ℤ/2`-space `Y`, and let
`W` be an open invariant subspace of `Y` that contains the zeros of `ψ`. If `ht W ≤ k`, then
`ht Y ≤ k + 1`. -/
theorem HeightLE.succ_of_odd {k : ℕ} (hW : HeightLE W k) (j : EquivariantMap ℤˣ W Y)
    (hj : IsOpenEmbedding j.toContinuousMap) (ψ : C(Y, ℝ)) (hψ : ∀ y, ψ ((-1 : ℤˣ) • y) = -ψ y)
    (h0 : ∀ y, ψ y = 0 → y ∈ range j.toContinuousMap) : HeightLE Y (k + 1) := by
  intro hY
  have hWc := isQuotientCoveringMap_orbitMap (X := W)
  have hjs (x : W) : j.toContinuousMap ((-1 : ℤˣ) • x) = (-1 : ℤˣ) • j.toContinuousMap x :=
    j.map_smul' (-1) x
  have hf : Function.FactorsThrough ((orbitMap Y).comp j.toContinuousMap) (orbitMap W) := by
    intro a b hab
    obtain ⟨g, rfl⟩ := hWc.apply_eq_iff_mem_orbit.mp hab
    change orbitMap Y (j.toContinuousMap (g • b)) = orbitMap Y (j.toContinuousMap b)
    rw [j.map_smul', orbitMap_smul]
  let g := hWc.toIsQuotientMap.lift _ hf
  have comm (e : W) : orbitMap Y (j.toContinuousMap e) = g (orbitMap W e) :=
    (DFunLike.congr_fun (hWc.toIsQuotientMap.lift_comp _ hf) e).symm
  have hYo : IsOpenMap (orbitMap Y) := hY.isCoveringMap.isOpenMap
  have hg : IsOpenEmbedding g := by
    refine .of_continuous_injective_isOpenMap g.continuous ?_ ?_
    · intro a b hab
      obtain ⟨a, rfl⟩ := hWc.surjective a
      obtain ⟨b, rfl⟩ := hWc.surjective b
      rw [← comm, ← comm] at hab
      obtain ⟨u, hu⟩ := hY.apply_eq_iff_mem_orbit.mp hab
      refine hWc.apply_eq_iff_mem_orbit.mpr ⟨u, hj.injective ?_⟩
      exact (j.map_smul' u b).trans hu
    · intro O hO
      have : g '' O = orbitMap Y '' (j.toContinuousMap '' (orbitMap W ⁻¹' O)) := by
        ext y
        constructor
        · rintro ⟨w, hw, rfl⟩
          obtain ⟨w, rfl⟩ := hWc.surjective w
          exact ⟨_, ⟨w, hw, rfl⟩, comm w⟩
        · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
          exact ⟨_, hw, (comm w).symm⟩
      rw [this]
      exact hYo _ (hj.isOpenMap _ (hO.preimage (orbitMap W).continuous))
  have hpos := positive_embedding hY ψ hψ
  set q : {e : Y // 0 < ψ e} → Orbits Y := fun x => orbitMap Y x.val
  refine power_succ_eq_zero (w₁ hY) k hg.isOpen_range hpos.isOpen_range ?_ ?_ ?_
  · refine eq_univ_of_forall fun b => ?_
    obtain ⟨y, rfl⟩ := hY.surjective b
    rcases lt_trichotomy (ψ y) 0 with h | h | h
    · exact Or.inl ⟨⟨(-1 : ℤˣ) • y, by rw [hψ]; linarith⟩, hY.map_smul _⟩
    · obtain ⟨w, hw⟩ := h0 y h
      exact Or.inr ⟨orbitMap W w, by rw [← comm, hw]⟩
    · exact Or.inl ⟨⟨y, h⟩, rfl⟩
  · let e := hpos.toIsEmbedding.toHomeomorph
    refine restrict_zero_of_section _ (⟨fun x => (e.symm x).val,
      continuous_subtype_val.comp e.symm.continuous⟩ : C(range q, Y)) (fun x => ?_) _
      (pull_w₁_eq_zero hY)
    exact congrArg Subtype.val (e.apply_symm_apply x)
  · let e := hg.toIsEmbedding.toHomeomorph
    have hinc : inc (range g) = TopCat.ofHom (⟨e.symm, e.symm.continuous⟩ : C(range g, Orbits W)) ≫
        TopCat.ofHom g :=
      ConcreteCategory.hom_ext _ _ fun b => (congrArg Subtype.val (e.apply_symm_apply b)).symm
    have pull := w₁_natural hWc hY j.toContinuousMap g comm hjs
    have hz : TopCat.singularCohomologyMap (TopCat.ofHom g) _ (power (w₁ hY) k) = 0 := by
      have h1 := Geometry.height_map (w₁ hY) g k
      have h2 : power (w₁ hWc) k = 0 := hW hWc
      rw [← pull] at h2
      exact h1.trans h2
    rw [hinc, TopCat.singularCohomologyMap_comp, ModuleCat.comp_apply, hz, map_zero]

end OddFunction

/-! ### Twisted products -/

/-- An involution of a `ℤ/2`-space that commutes with the action. -/
structure Twist (Z : Type) [TopologicalSpace Z] [MulAction ℤˣ Z] where
  /-- The involution. -/
  map : C(Z, Z)
  map_map : ∀ z, map (map z) = z
  map_neg : ∀ z, map ((-1 : ℤˣ) • z) = (-1 : ℤˣ) • map z

section TwistProd

variable {X Z : Type} [TopologicalSpace X] [MulAction ℤˣ X] [TopologicalSpace Z] [MulAction ℤˣ Z]

/-- The product `X × Z`, as a space with the involution `(x, z) ↦ (-x, T z)`. -/
def TwistPre (X : Type) (_ : Twist Z) : Type := X × Z

variable (T : Twist Z)

instance : TopologicalSpace (TwistPre X T) := inferInstanceAs (TopologicalSpace (X × Z))

instance [T2Space X] [T2Space Z] : T2Space (TwistPre X T) := inferInstanceAs (T2Space (X × Z))

omit [TopologicalSpace X] in
theorem twistPre_involutive :
    Function.Involutive fun p : TwistPre X T => (((-1 : ℤˣ) • p.1, T.map p.2) : X × Z) :=
  fun p => Prod.ext (neg_one_smul_neg_one_smul p.1) (T.map_map p.2)

instance : MulAction ℤˣ (TwistPre X T) := ofInvolution _ (twistPre_involutive T)

omit [TopologicalSpace X] in
theorem twistPre_smul (p : TwistPre X T) :
    (-1 : ℤˣ) • p = (((-1 : ℤˣ) • p.1, T.map p.2) : X × Z) :=
  ofInvolution_neg_one_smul (twistPre_involutive T) p

instance [ContinuousConstSMul ℤˣ X] : ContinuousConstSMul ℤˣ (TwistPre X T) :=
  continuousConstSMul_ofInvolution (twistPre_involutive T) (by
    change Continuous fun p : X × Z => (((-1 : ℤˣ) • p.1, T.map p.2) : X × Z)
    fun_prop)

instance [IsCancelSMul ℤˣ X] : IsCancelSMul ℤˣ (TwistPre X T) :=
  isCancelSMul_ofInvolution (twistPre_involutive T) fun p h =>
    neg_one_smul_ne p.1 (congrArg Prod.fst h)

/-- The twisted product `X ×_{ℤ/2} Z`, the quotient of `X × Z` by `(x, z) ∼ (-x, T z)`. -/
def TwistProd (X : Type) [MulAction ℤˣ X] (T : Twist Z) : Type :=
  Orbits (TwistPre X T)

instance : TopologicalSpace (TwistProd X T) := inferInstanceAs (TopologicalSpace (Orbits _))

/-- The class `[x, z]` in the twisted product. -/
def TwistProd.mk : C(X × Z, TwistProd X T) := orbitMap (TwistPre X T)

theorem TwistProd.isQuotientMap_mk : IsQuotientMap (TwistProd.mk (X := X) T) :=
  isQuotientMap_quotient_mk'

theorem TwistProd.exists_mk (q : TwistProd X T) : ∃ x z, TwistProd.mk T (x, z) = q := by
  obtain ⟨p, rfl⟩ := (TwistProd.isQuotientMap_mk T).surjective q
  exact ⟨p.1, p.2, rfl⟩

theorem TwistProd.mk_eq_iff {x x' : X} {z z' : Z} :
    TwistProd.mk T (x, z) = TwistProd.mk T (x', z') ↔
      (x = x' ∧ z = z') ∨ (x = (-1 : ℤˣ) • x' ∧ z = T.map z') := by
  let p : TwistPre X T := (x, z)
  let p' : TwistPre X T := (x', z')
  have h : TwistProd.mk T (x, z) = TwistProd.mk T (x', z') ↔ ∃ g : ℤˣ, g • p' = p :=
    Quotient.eq (r := MulAction.orbitRel ℤˣ (TwistPre X T))
  rw [h]
  constructor
  · rintro ⟨g, hg⟩
    rcases Int.units_eq_one_or g with rfl | rfl
    · rw [one_smul] at hg
      exact Or.inl ⟨(congrArg Prod.fst hg).symm, (congrArg Prod.snd hg).symm⟩
    · rw [twistPre_smul] at hg
      exact Or.inr ⟨(congrArg Prod.fst hg).symm, (congrArg Prod.snd hg).symm⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨1, one_smul _ _⟩
    · exact ⟨-1, twistPre_smul T p'⟩

theorem TwistProd.mk_neg_map (x : X) (z : Z) :
    TwistProd.mk T ((-1 : ℤˣ) • x, T.map z) = TwistProd.mk T (x, z) :=
  (TwistProd.mk_eq_iff T).2 (Or.inr ⟨rfl, rfl⟩)

theorem TwistProd.mk_neg_left (x : X) (z : Z) :
    TwistProd.mk T ((-1 : ℤˣ) • x, z) = TwistProd.mk T (x, T.map z) := by
  rw [← TwistProd.mk_neg_map T x (T.map z), T.map_map]

theorem TwistProd.factorsThrough {A : Type*} [TopologicalSpace A] {f : C(X × Z, A)}
    (hf : ∀ x z, f ((-1 : ℤˣ) • x, T.map z) = f (x, z)) :
    Function.FactorsThrough f (TwistProd.mk (X := X) T) := by
  rintro ⟨x, z⟩ ⟨x', z'⟩ h
  rcases (TwistProd.mk_eq_iff T).1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact hf x' z'

/-- Maps out of a twisted product. -/
def TwistProd.lift {A : Type*} [TopologicalSpace A] (f : C(X × Z, A))
    (hf : ∀ x z, f ((-1 : ℤˣ) • x, T.map z) = f (x, z)) : C(TwistProd X T, A) :=
  (TwistProd.isQuotientMap_mk T).lift f (TwistProd.factorsThrough T hf)

@[simp] theorem TwistProd.lift_mk {A : Type*} [TopologicalSpace A] (f : C(X × Z, A))
    (hf : ∀ x z, f ((-1 : ℤˣ) • x, T.map z) = f (x, z)) (p : X × Z) :
    TwistProd.lift T f hf (TwistProd.mk T p) = f p :=
  DFunLike.congr_fun ((TwistProd.isQuotientMap_mk T).lift_comp f (TwistProd.factorsThrough T hf)) p

variable [ContinuousConstSMul ℤˣ Z]

/-- The involution `[x, z] ↦ [x, -z]`. -/
def TwistProd.neg : C(TwistProd X T, TwistProd X T) :=
  TwistProd.lift T ((TwistProd.mk T).comp ⟨fun p => (p.1, (-1 : ℤˣ) • p.2), by fun_prop⟩)
    fun x z => by
      change TwistProd.mk T ((-1 : ℤˣ) • x, (-1 : ℤˣ) • T.map z) = TwistProd.mk T (x, (-1 : ℤˣ) • z)
      rw [← T.map_neg, TwistProd.mk_neg_map]

theorem TwistProd.neg_mk (x : X) (z : Z) :
    TwistProd.neg T (TwistProd.mk T (x, z)) = TwistProd.mk T (x, (-1 : ℤˣ) • z) :=
  TwistProd.lift_mk T _ _ _

theorem TwistProd.neg_involutive : Function.Involutive (TwistProd.neg (X := X) T) := fun q => by
  obtain ⟨x, z, rfl⟩ := TwistProd.exists_mk T q
  rw [TwistProd.neg_mk, TwistProd.neg_mk, neg_one_smul_neg_one_smul]

instance : MulAction ℤˣ (TwistProd X T) := ofInvolution _ (TwistProd.neg_involutive T)

@[simp] theorem TwistProd.smul_mk (x : X) (z : Z) :
    (-1 : ℤˣ) • TwistProd.mk T (x, z) = TwistProd.mk T (x, (-1 : ℤˣ) • z) :=
  (ofInvolution_neg_one_smul (TwistProd.neg_involutive T) _).trans (TwistProd.neg_mk T x z)

instance : ContinuousConstSMul ℤˣ (TwistProd X T) :=
  continuousConstSMul_ofInvolution (TwistProd.neg_involutive T) (TwistProd.neg T).continuous

instance [IsCancelSMul ℤˣ X] [IsCancelSMul ℤˣ Z] : IsCancelSMul ℤˣ (TwistProd X T) :=
  isCancelSMul_of_ne fun q h => by
    obtain ⟨x, z, rfl⟩ := TwistProd.exists_mk T q
    rw [TwistProd.smul_mk, TwistProd.mk_eq_iff] at h
    rcases h with ⟨-, h⟩ | ⟨h, -⟩
    · exact neg_one_smul_ne z h
    · exact neg_one_smul_ne x h.symm

instance [T2Space X] [T2Space Z] [ContinuousConstSMul ℤˣ X] : T2Space (TwistProd X T) := by
  have : ContinuousSMul ℤˣ (TwistPre X T) := ⟨continuous_prod_of_discrete_left.mpr fun g =>
    continuous_const_smul g⟩
  exact t2Space_orbitRel_quotient (G := ℤˣ) (X := TwistPre X T)

/-- An equivariant map from a twisted product. -/
def TwistProd.liftEquivariant {A : Type} [TopologicalSpace A] [MulAction ℤˣ A] (f : C(X × Z, A))
    (hf : ∀ x z, f ((-1 : ℤˣ) • x, T.map z) = f (x, z))
    (hs : ∀ x z, f (x, (-1 : ℤˣ) • z) = (-1 : ℤˣ) • f (x, z)) :
    EquivariantMap ℤˣ (TwistProd X T) A :=
  ⟨TwistProd.lift T f hf, fun g q => by
    obtain ⟨x, z, rfl⟩ := TwistProd.exists_mk T q
    rcases Int.units_eq_one_or g with rfl | rfl
    · rw [one_smul, one_smul]
    · rw [TwistProd.smul_mk, TwistProd.lift_mk, TwistProd.lift_mk, hs]⟩

variable {Z' : Type} [TopologicalSpace Z'] [MulAction ℤˣ Z'] [ContinuousConstSMul ℤˣ Z']
  (T' : Twist Z')

/-- A map `Z → Z'` that respects both involutions induces an equivariant map of twisted
products. -/
def TwistProd.map (X : Type) [TopologicalSpace X] [MulAction ℤˣ X] (g : C(Z, Z'))
    (h₁ : ∀ z, g (T.map z) = T'.map (g z)) (h₂ : ∀ z, g ((-1 : ℤˣ) • z) = (-1 : ℤˣ) • g z) :
    EquivariantMap ℤˣ (TwistProd X T) (TwistProd X T') :=
  TwistProd.liftEquivariant T ((TwistProd.mk T').comp ⟨fun p => (p.1, g p.2), by fun_prop⟩)
    (fun x z => by
      change TwistProd.mk T' (_, g (T.map z)) = TwistProd.mk T' (x, g z)
      rw [h₁, TwistProd.mk_neg_map])
    fun x z => by
      change TwistProd.mk T' (x, g ((-1 : ℤˣ) • z)) = (-1 : ℤˣ) • TwistProd.mk T' (x, g z)
      rw [h₂, TwistProd.smul_mk]

variable {T T'}

@[simp] theorem TwistProd.map_mk {g : C(Z, Z')} (h₁ : ∀ z, g (T.map z) = T'.map (g z))
    (h₂ : ∀ z, g ((-1 : ℤˣ) • z) = (-1 : ℤˣ) • g z) (x : X) (z : Z) :
    (TwistProd.map T T' X g h₁ h₂).toContinuousMap (TwistProd.mk T (x, z)) =
      TwistProd.mk T' (x, g z) := by
  exact TwistProd.lift_mk T ((TwistProd.mk T').comp ⟨fun p => (p.1, g p.2), by fun_prop⟩)
    (fun x z => by
      change TwistProd.mk T' (_, g (T.map z)) = TwistProd.mk T' (x, g z)
      rw [h₁, TwistProd.mk_neg_map]) (x, z)

theorem TwistProd.isOpenEmbedding_map [ContinuousConstSMul ℤˣ X] {g : C(Z, Z')}
    (h₁ : ∀ z, g (T.map z) = T'.map (g z)) (h₂ : ∀ z, g ((-1 : ℤˣ) • z) = (-1 : ℤˣ) • g z)
    (hg : IsOpenEmbedding g) :
    IsOpenEmbedding (TwistProd.map T T' X g h₁ h₂).toContinuousMap := by
  refine .of_continuous_injective_isOpenMap (ContinuousMap.continuous _) ?_ ?_
  · intro a b hab
    obtain ⟨x, z, rfl⟩ := TwistProd.exists_mk T a
    obtain ⟨x', z', rfl⟩ := TwistProd.exists_mk T b
    rw [TwistProd.map_mk, TwistProd.map_mk, TwistProd.mk_eq_iff, ← h₁] at hab
    rw [TwistProd.mk_eq_iff]
    exact hab.imp (And.imp_right (hg.injective ·)) (And.imp_right (hg.injective ·))
  · intro O hO
    have ho : IsOpenMap (TwistProd.mk (X := X) T') :=
      isOpenMap_quotient_mk'_mul (Γ := ℤˣ) (T := TwistPre X T')
    have : (TwistProd.map T T' X g h₁ h₂).toContinuousMap '' O =
        TwistProd.mk T' '' (Prod.map id g '' (TwistProd.mk T ⁻¹' O)) := by
      ext y
      constructor
      · rintro ⟨w, hw, rfl⟩
        obtain ⟨x, z, rfl⟩ := TwistProd.exists_mk T w
        exact ⟨_, ⟨(x, z), hw, rfl⟩, (TwistProd.map_mk h₁ h₂ x z).symm⟩
      · rintro ⟨_, ⟨⟨x, z⟩, hw, rfl⟩, rfl⟩
        exact ⟨_, hw, TwistProd.map_mk h₁ h₂ x z⟩
    rw [this]
    exact ho _ ((IsOpenMap.id.prodMap hg.isOpenMap) _ (hO.preimage (TwistProd.mk T).continuous))

end TwistProd

/-! ### Spheres with a reflection -/

section Sphere

/-- The reflection `(x₀, x₁, …, xₙ) ↦ (-x₀, x₁, …, xₙ)` of `Sⁿ`, as a continuous map. -/
def flipZeroMap (n : ℕ) : C(Sphere n, Sphere n) :=
  ⟨fun x => ⟨WithLp.toLp 2 fun i => if i = 0 then -(x : EuclideanSpace ℝ (Fin (n + 1))) i
      else (x : EuclideanSpace ℝ (Fin (n + 1))) i, by
        have h1 := EuclideanSpace.real_norm_sq_eq (x : EuclideanSpace ℝ (Fin (n + 1)))
        rw [mem_sphere_zero_iff_norm.mp x.2] at h1
        rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
          EuclideanSpace.real_norm_sq_eq, h1]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h : i = 0 <;> simp [h]⟩,
    Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
      by_cases h : i = 0
      · simp only [h, ↓reduceIte]
        fun_prop
      · simp only [h, ↓reduceIte]
        fun_prop)) _⟩

theorem flipZeroMap_apply {n : ℕ} (x : Sphere n) (i : Fin (n + 1)) :
    (flipZeroMap n x : EuclideanSpace ℝ (Fin (n + 1))) i =
      if i = 0 then -(x : EuclideanSpace ℝ (Fin (n + 1))) i
      else (x : EuclideanSpace ℝ (Fin (n + 1))) i := rfl

/-- The reflection of `Sⁿ` in the first coordinate, which commutes with the antipodal action. -/
def flipZero (n : ℕ) : Twist (Sphere n) where
  map := flipZeroMap n
  map_map x := by
    refine Subtype.ext (PiLp.ext fun i => ?_)
    rw [flipZeroMap_apply, flipZeroMap_apply]
    by_cases h : i = 0 <;> simp [h]
  map_neg x := by
    rw [TauCeti.Sphere.neg_one_smul, TauCeti.Sphere.neg_one_smul]
    refine Subtype.ext (PiLp.ext fun i => ?_)
    rw [coe_neg_sphere, PiLp.neg_apply, flipZeroMap_apply, flipZeroMap_apply]
    by_cases h : i = 0 <;> simp [h]

theorem flipZero_apply {n : ℕ} (x : Sphere n) (i : Fin (n + 1)) :
    ((flipZero n).map x : EuclideanSpace ℝ (Fin (n + 1))) i =
      if i = 0 then -(x : EuclideanSpace ℝ (Fin (n + 1))) i
      else (x : EuclideanSpace ℝ (Fin (n + 1))) i := rfl

/-- The point `(√(1 - t²) u, t)` of `Sⁿ⁺¹`, for `u ∈ Sⁿ` and `|t| ≤ 1`. -/
def latitude (n : ℕ) : C(Sphere n × Icc (-1 : ℝ) 1, Sphere (n + 1)) :=
  ⟨fun p => ⟨WithLp.toLp 2 (Fin.snoc
      (fun i => √(1 - (p.2 : ℝ) ^ 2) * (p.1 : EuclideanSpace ℝ (Fin (n + 1))) i) (p.2 : ℝ)), by
    have h0 : 0 ≤ 1 - (p.2 : ℝ) ^ 2 := by nlinarith [p.2.2.1, p.2.2.2]
    have h1 := EuclideanSpace.real_norm_sq_eq (p.1 : EuclideanSpace ℝ (Fin (n + 1)))
    rw [mem_sphere_zero_iff_norm.mp p.1.2] at h1
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, mul_pow, Real.sq_sqrt h0]
    rw [← Finset.mul_sum, ← h1]
    ring⟩,
   Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last]
      fun_prop
    · simp only [Fin.snoc_castSucc]
      fun_prop)) _⟩

theorem latitude_castSucc {n : ℕ} (u : Sphere n) (t : Icc (-1 : ℝ) 1) (i : Fin (n + 1)) :
    (latitude n (u, t) : EuclideanSpace ℝ (Fin (n + 2))) i.castSucc =
      √(1 - (t : ℝ) ^ 2) * (u : EuclideanSpace ℝ (Fin (n + 1))) i := by
  simp [latitude]

theorem latitude_last {n : ℕ} (u : Sphere n) (t : Icc (-1 : ℝ) 1) :
    (latitude n (u, t) : EuclideanSpace ℝ (Fin (n + 2))) (Fin.last _) = t := by
  simp [latitude]

theorem latitude_flip {n : ℕ} (u : Sphere n) (t : Icc (-1 : ℝ) 1) :
    latitude n ((flipZero n).map u, t) = (flipZero (n + 1)).map (latitude n (u, t)) := by
  ext i
  rw [flipZero_apply]
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [latitude_last, latitude_last, ite_eq_right (Fin.last_pos.ne')]
  · rw [latitude_castSucc, latitude_castSucc, flipZero_apply]
    by_cases h : j = 0 <;> simp [h]

theorem latitude_neg_zero {n : ℕ} (u : Sphere n) :
    latitude n ((-1 : ℤˣ) • u, ⟨0, by simp⟩) = (-1 : ℤˣ) • latitude n (u, ⟨0, by simp⟩) := by
  rw [TauCeti.Sphere.neg_one_smul, TauCeti.Sphere.neg_one_smul]
  ext i
  rw [coe_neg_sphere, PiLp.neg_apply]
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [latitude_last, latitude_last]
    simp
  · rw [latitude_castSucc, latitude_castSucc]
    simp

theorem latitude_one {n : ℕ} (u v : Sphere n) :
    latitude n (u, ⟨1, by simp⟩) = latitude n (v, ⟨1, by simp⟩) := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [latitude_last, latitude_last]
  · rw [latitude_castSucc, latitude_castSucc]
    simp

/-- The invariant subset of the points of `Sⁿ⁺¹` other than the two poles. -/
def polesCompl (n : ℕ) : SubMulAction ℤˣ (Sphere (n + 1)) where
  carrier := {y | |(y : EuclideanSpace ℝ (Fin (n + 2))) (Fin.last _)| < 1}
  smul_mem' g y hy := by
    rcases Int.units_eq_one_or g with rfl | rfl
    · rwa [one_smul]
    · rw [Set.mem_ofPred_eq, TauCeti.Sphere.neg_one_smul, coe_neg_sphere, PiLp.neg_apply, abs_neg]
      exact hy

theorem isOpen_polesCompl (n : ℕ) : IsOpen (polesCompl n : Set (Sphere (n + 1))) :=
  isOpen_lt (by fun_prop) continuous_const

theorem abs_last_flip {n : ℕ} (y : Sphere (n + 1)) :
    ((flipZero (n + 1)).map y : EuclideanSpace ℝ (Fin (n + 2))) (Fin.last _) =
      (y : EuclideanSpace ℝ (Fin (n + 2))) (Fin.last _) := by
  rw [flipZero_apply, ite_eq_right (Fin.last_pos.ne')]

/-- The reflection on the complement of the poles. -/
def flipPolesCompl (n : ℕ) : Twist (polesCompl n) where
  map := ⟨fun y => ⟨(flipZero (n + 1)).map y, by
    have := y.2
    change |_| < 1
    rw [abs_last_flip]
    exact this⟩, by fun_prop⟩
  map_map y := Subtype.ext ((flipZero (n + 1)).map_map y)
  map_neg y := Subtype.ext ((flipZero (n + 1)).map_neg y)

theorem norm_init_sq {n : ℕ} (y : Sphere (n + 1)) :
    ∑ i : Fin (n + 1), (y : EuclideanSpace ℝ (Fin (n + 2))) i.castSucc ^ 2 =
      1 - (y : EuclideanSpace ℝ (Fin (n + 2))) (Fin.last _) ^ 2 := by
  have h1 := EuclideanSpace.real_norm_sq_eq (y : EuclideanSpace ℝ (Fin (n + 2)))
  rw [mem_sphere_zero_iff_norm.mp y.2, Fin.sum_univ_castSucc] at h1
  linarith

theorem one_sub_last_sq_pos {n : ℕ} (y : polesCompl n) :
    0 < 1 - (y : EuclideanSpace ℝ (Fin (n + 2))) (Fin.last _) ^ 2 := by
  have h : |(y : EuclideanSpace ℝ (Fin (n + 2))) (Fin.last _)| < 1 := y.2
  have := (sq_lt_one_iff_abs_lt_one _).mpr h
  linarith

/-- The projection of the complement of the poles to the equator along the meridians. -/
def toEquator (n : ℕ) : C(polesCompl n, Sphere n) :=
  ⟨fun y => ⟨WithLp.toLp 2 fun i =>
      (√(1 - (y : EuclideanSpace ℝ (Fin (n + 2))) (Fin.last _) ^ 2))⁻¹ *
        (y : EuclideanSpace ℝ (Fin (n + 2))) i.castSucc, by
    have h := one_sub_last_sq_pos y
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      EuclideanSpace.real_norm_sq_eq]
    simp only [mul_pow, inv_pow, Real.sq_sqrt h.le]
    rw [← Finset.mul_sum, norm_init_sq, inv_mul_cancel₀ h.ne', one_pow]⟩,
   Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
    (Continuous.inv₀ (by fun_prop) fun y => (Real.sqrt_pos.mpr (one_sub_last_sq_pos y)).ne').mul
      (by fun_prop))) _⟩

theorem toEquator_apply {n : ℕ} (y : polesCompl n) (i : Fin (n + 1)) :
    (toEquator n y : EuclideanSpace ℝ (Fin (n + 1))) i =
      (√(1 - (y : EuclideanSpace ℝ (Fin (n + 2))) (Fin.last _) ^ 2))⁻¹ *
        (y : EuclideanSpace ℝ (Fin (n + 2))) i.castSucc := rfl

theorem toEquator_flip {n : ℕ} (y : polesCompl n) :
    toEquator n ((flipPolesCompl n).map y) = (flipZero n).map (toEquator n y) := by
  ext i
  rw [flipZero_apply, toEquator_apply, toEquator_apply]
  change (√(1 - ((flipZero (n + 1)).map y : EuclideanSpace ℝ (Fin (n + 2))) (Fin.last _) ^ 2))⁻¹ *
    ((flipZero (n + 1)).map y : EuclideanSpace ℝ (Fin (n + 2))) i.castSucc = _
  rw [abs_last_flip, flipZero_apply]
  by_cases h : i = 0 <;> simp [h]

theorem toEquator_neg {n : ℕ} (y : polesCompl n) :
    toEquator n ((-1 : ℤˣ) • y) = (-1 : ℤˣ) • toEquator n y := by
  have h : (((-1 : ℤˣ) • y : polesCompl n) : Sphere (n + 1)) = -(y : Sphere (n + 1)) :=
    TauCeti.Sphere.neg_one_smul _
  rw [TauCeti.Sphere.neg_one_smul]
  ext i
  rw [coe_neg_sphere, PiLp.neg_apply, toEquator_apply, toEquator_apply, h, coe_neg_sphere]
  simp

end Sphere

/-! ### The height of the twisted product with a sphere -/

section HeightTwist

variable {X : Type} [TopologicalSpace X] [MulAction ℤˣ X] [T2Space X] [ContinuousConstSMul ℤˣ X]
  [IsCancelSMul ℤˣ X]

/-- The one-step lower bound: `ht (X ×_{ℤ/2} Sⁿ_b) ≥ d` implies `ht (X ×_{ℤ/2} Sⁿ⁺¹_b) ≥ d + 1`. -/
theorem HeightGE.twistProd_succ {n d : ℕ} (h : HeightGE (TwistProd X (flipZero n)) d) :
    HeightGE (TwistProd X (flipZero (n + 1))) (d + 1) := by
  let g (t : Icc (-1 : ℝ) 1) : C(Sphere n, Sphere (n + 1)) :=
    ⟨fun u => latitude n (u, t), by fun_prop⟩
  let G : C(TwistProd X (flipZero n), C(unitInterval, TwistProd X (flipZero (n + 1)))) :=
    TwistProd.lift _ (ContinuousMap.curry ⟨fun p : (X × Sphere n) × unitInterval =>
      TwistProd.mk (flipZero (n + 1)) (p.1.1, latitude n (p.1.2, ⟨p.2, by
        constructor <;> linarith [p.2.2.1, p.2.2.2]⟩)), by fun_prop⟩) fun x z => by
      ext t
      change TwistProd.mk _ ((-1 : ℤˣ) • x, latitude n ((flipZero n).map z, _)) =
        TwistProd.mk _ (x, latitude n (z, _))
      rw [latitude_flip, TwistProd.mk_neg_map]
  have hG (x : X) (z : Sphere n) (t : unitInterval) : G (TwistProd.mk _ (x, z)) t =
      TwistProd.mk _ (x, latitude n (z, ⟨t, by constructor <;> linarith [t.2.1, t.2.2]⟩)) := by
    exact DFunLike.congr_fun (TwistProd.lift_mk (flipZero n) _ _ (x, z)) t
  let f := TwistProd.map (flipZero n) (flipZero (n + 1)) X (g ⟨0, by simp⟩)
    (fun z => latitude_flip z _) latitude_neg_zero
  let k : C(TwistProd X (flipZero n), TwistProd X (flipZero (n + 1))) :=
    ⟨fun q => G q 1, by fun_prop⟩
  refine h.succ_of_homotopic_invariant f k (fun q => ?_) ⟨⟨⟨fun p => G p.2 p.1, by fun_prop⟩, ?_, ?_⟩⟩
  · obtain ⟨x, z, rfl⟩ := TwistProd.exists_mk _ q
    change G ((-1 : ℤˣ) • TwistProd.mk _ (x, z)) 1 = G (TwistProd.mk _ (x, z)) 1
    rw [TwistProd.smul_mk, hG, hG]
    exact congrArg (fun y => TwistProd.mk _ (x, y)) (latitude_one _ _)
  · intro q
    obtain ⟨x, z, rfl⟩ := TwistProd.exists_mk _ q
    exact (hG x z 0).trans (TwistProd.map_mk (g := g ⟨0, by simp⟩) _ _ x z).symm
  · intro q
    rfl

/-- The one-step upper bound: `ht (X ×_{ℤ/2} Sⁿ_b) ≤ d` implies `ht (X ×_{ℤ/2} Sⁿ⁺¹_b) ≤ d + 1`. -/
theorem HeightLE.twistProd_succ {n d : ℕ} (h : HeightLE (TwistProd X (flipZero n)) d) :
    HeightLE (TwistProd X (flipZero (n + 1))) (d + 1) := by
  have hW : HeightLE (TwistProd X (flipPolesCompl n)) d :=
    h.pullback (TwistProd.map _ _ X (toEquator n) toEquator_flip toEquator_neg)
  let ψ : C(TwistProd X (flipZero (n + 1)), ℝ) := TwistProd.lift _
    ⟨fun p => (p.2 : EuclideanSpace ℝ (Fin (n + 2))) (Fin.last _), by fun_prop⟩
    fun x z => abs_last_flip z
  refine hW.succ_of_odd (TwistProd.map (flipPolesCompl n) (flipZero (n + 1)) X
    ⟨Subtype.val, continuous_subtype_val⟩ (fun _ => rfl) (fun _ => rfl))
    (TwistProd.isOpenEmbedding_map _ _ (isOpen_polesCompl n).isOpenEmbedding_subtypeVal)
    ψ (fun q => ?_) (fun q hq => ?_)
  · obtain ⟨x, z, rfl⟩ := TwistProd.exists_mk _ q
    rw [TwistProd.smul_mk, TwistProd.lift_mk, TwistProd.lift_mk]
    change (((-1 : ℤˣ) • z : Sphere (n + 1)) : EuclideanSpace ℝ (Fin (n + 2))) (Fin.last _) = _
    rw [TauCeti.Sphere.neg_one_smul, coe_neg_sphere, PiLp.neg_apply]
    rfl
  · obtain ⟨x, z, rfl⟩ := TwistProd.exists_mk _ q
    rw [TwistProd.lift_mk] at hq
    refine ⟨TwistProd.mk _ (x, ⟨z, ?_⟩), TwistProd.map_mk _ _ _ _⟩
    change |(z : EuclideanSpace ℝ (Fin (n + 2))) (Fin.last _)| < 1
    rw [show (z : EuclideanSpace ℝ (Fin (n + 2))) (Fin.last _) = 0 from hq, abs_zero]
    exact one_pos

theorem sphereZero_coord (z : Sphere 0) :
    (z : EuclideanSpace ℝ (Fin 1)) 0 = 1 ∨ (z : EuclideanSpace ℝ (Fin 1)) 0 = -1 := by
  have h1 := EuclideanSpace.real_norm_sq_eq (z : EuclideanSpace ℝ (Fin 1))
  rw [mem_sphere_zero_iff_norm.mp z.2, Fin.sum_univ_one] at h1
  have : ((z : EuclideanSpace ℝ (Fin 1)) 0 - 1) * ((z : EuclideanSpace ℝ (Fin 1)) 0 + 1) = 0 := by
    linarith
  rcases mul_eq_zero.1 this with h | h
  · left; linarith
  · right; linarith

theorem flipZero_zero (z : Sphere 0) : (flipZero 0).map z = (-1 : ℤˣ) • z := by
  rw [TauCeti.Sphere.neg_one_smul]
  ext i
  have hi : i = 0 := Fin.fin_one_eq_zero i
  rw [flipZero_apply, hi]
  simp

/-- The equivariant map `X → X ×_{ℤ/2} S⁰_b`, `x ↦ [x, 1]`. -/
def toTwistProdZero (X : Type) [TopologicalSpace X] [MulAction ℤˣ X] (e : Sphere 0) : EquivariantMap ℤˣ X (TwistProd X (flipZero 0)) :=
  ⟨(TwistProd.mk _).comp ⟨fun x => (x, e), by fun_prop⟩, fun g x => by
    rcases Int.units_eq_one_or g with rfl | rfl
    · rw [one_smul, one_smul]
    · change TwistProd.mk _ ((-1 : ℤˣ) • x, e) = (-1 : ℤˣ) • TwistProd.mk _ (x, e)
      rw [TwistProd.mk_neg_left, TwistProd.smul_mk, flipZero_zero]⟩

open Classical in
/-- The equivariant map `X ×_{ℤ/2} S⁰_b → X`, `[x, z] ↦ z x`. -/
def ofTwistProdZero (X : Type) [TopologicalSpace X] [MulAction ℤˣ X] [ContinuousConstSMul ℤˣ X] :
    EquivariantMap ℤˣ (TwistProd X (flipZero 0)) X :=
  TwistProd.liftEquivariant _
    ⟨fun p => if 0 < (p.2 : EuclideanSpace ℝ (Fin 1)) 0 then p.1 else (-1 : ℤˣ) • p.1, by
      have hc : IsClopen {p : X × Sphere 0 | 0 < (p.2 : EuclideanSpace ℝ (Fin 1)) 0} := by
        refine ⟨?_, isOpen_lt continuous_const (by fun_prop)⟩
        have : {p : X × Sphere 0 | 0 < (p.2 : EuclideanSpace ℝ (Fin 1)) 0} =
            {p | 1 ≤ (p.2 : EuclideanSpace ℝ (Fin 1)) 0} := by
          ext p
          rcases sphereZero_coord p.2 with h | h <;> norm_num [h]
        rw [this]
        exact isClosed_le continuous_const (by fun_prop)
      refine Continuous.if (fun p hp => ?_) continuous_fst (by fun_prop)
      rw [hc.frontier_eq] at hp
      exact hp.elim⟩
    (fun x z => by
      change (if 0 < ((flipZero 0).map z : EuclideanSpace ℝ (Fin 1)) 0 then (-1 : ℤˣ) • x
        else (-1 : ℤˣ) • (-1 : ℤˣ) • x) = if 0 < (z : EuclideanSpace ℝ (Fin 1)) 0 then x
        else (-1 : ℤˣ) • x
      rw [flipZero_zero, TauCeti.Sphere.neg_one_smul, coe_neg_sphere, PiLp.neg_apply,
        neg_one_smul_neg_one_smul]
      rcases sphereZero_coord z with h | h <;> norm_num [h])
    fun x z => by
      change (if 0 < (((-1 : ℤˣ) • z : Sphere 0) : EuclideanSpace ℝ (Fin 1)) 0 then x
        else (-1 : ℤˣ) • x) = (-1 : ℤˣ) • if 0 < (z : EuclideanSpace ℝ (Fin 1)) 0 then x
        else (-1 : ℤˣ) • x
      rw [TauCeti.Sphere.neg_one_smul, coe_neg_sphere, PiLp.neg_apply]
      rcases sphereZero_coord z with h | h <;> norm_num [h, neg_one_smul_neg_one_smul]

/-- **Schultz's lower bound**: `ht X ≥ d` implies `ht (X ×_{ℤ/2} Sⁿ_b) ≥ d + n`. -/
theorem HeightGE.twistProd_sphere {d : ℕ} (h : HeightGE X d) (n : ℕ) :
    HeightGE (TwistProd X (flipZero n)) (d + n) := by
  induction n with
  | zero => exact h.map (toTwistProdZero X (Classical.choice (sphere_nonempty 0)))
  | succ n ih => exact ih.twistProd_succ

/-- The upper bound: `ht X ≤ d` implies `ht (X ×_{ℤ/2} Sⁿ_b) ≤ d + n`. -/
theorem HeightLE.twistProd_sphere {d : ℕ} (h : HeightLE X d) (n : ℕ) :
    HeightLE (TwistProd X (flipZero n)) (d + n) := by
  induction n with
  | zero => exact h.pullback (ofTwistProdZero X)
  | succ n ih => exact ih.twistProd_succ

/-- **Theorem 1.2** of T. Matsushita, *Some examples of non-tidy spaces*, Math. J. Okayama Univ. 59
(2017), 21–25, arXiv:1404.5848: `ht (X ×_{ℤ/2} Sⁿ_b) = ht X + n` for a Hausdorff space `X` with a
free involution. The inequality `≥` is due to C. Schultz, *Graph colorings, spaces of edges and
spaces of circuits*, Adv. Math. 221 (2009). -/
theorem ht_twistProd_sphere (X : Type) [TopologicalSpace X] [MulAction ℤˣ X] [T2Space X]
    [ContinuousConstSMul ℤˣ X] [IsCancelSMul ℤˣ X] (n : ℕ) :
    ht (TwistProd X (flipZero n)) = ht X + n := by
  rcases isEmpty_or_nonempty X with hX | hX
  · have : IsEmpty (TwistProd X (flipZero n)) :=
      ⟨fun q => hX.false (TwistProd.exists_mk _ q).choose⟩
    rw [ht_eq_bot_iff.mpr hX, ht_eq_bot_iff.mpr this, WithBot.bot_add]
  by_cases htop : ∀ d, HeightGE X d
  · rw [ht_eq_top_iff.mpr htop, ht_eq_top_iff.mpr fun d =>
      ((htop d).twistProd_sphere n).mono (Nat.le_add_right d n)]
    rfl
  · classical
    push Not at htop
    have h1 := Nat.find_spec htop
    have h2 : Nat.find htop ≠ 0 := fun h => by
      rw [h] at h1
      exact h1 (heightGE_zero_iff.mpr hX)
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero h2
    have hge : HeightGE X d := not_not.mp (Nat.find_min htop (by omega))
    have hle : HeightLE X d := by
      rw [heightLE_iff_not_heightGE]
      rwa [hd] at h1
    rw [le_antisymm (ht_le_iff.mpr hle) (le_ht_iff.mpr hge), ← Nat.cast_add]
    exact le_antisymm (ht_le_iff.mpr (hle.twistProd_sphere n))
      (le_ht_iff.mpr (hge.twistProd_sphere n))

end HeightTwist

end TopComb.Z2
