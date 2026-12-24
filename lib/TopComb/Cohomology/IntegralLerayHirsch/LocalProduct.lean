module

public import TopComb.Cohomology.IntegralLerayHirsch.FreeHomology
public import TopComb.RelativeLerayHirsch.LocalProduct

/-!
# The Leray–Hirsch theorem for products of pairs over a principal ideal domain

Let `k` be a principal ideal domain, `A` a subspace of `F` such that `H_*(F, A; k)` is finitely
generated in every degree, and `S` a space. If finitely many classes
`c p i ∈ Hᵖ(S × F, S × A; k)` in every degree restrict to a basis of `Hᵖ(F, A; k)` on every fibre,
the Leray–Hirsch map `∏_{p + q = m} ∏_i H^q(S; k) → Hᵐ(S × F, S × A; k)` is bijective
(`TopComb.IntegralLerayHirsch.bijective_pairLerayHirsch_prodPair`), and the same holds for pairs
with a product chart (`TopComb.IntegralLerayHirsch.bijective_chart`).

As for coefficients in a field (`TopComb.bijective_pairLerayHirsch_prodPair`) the pair `(F, A)` is
replaced by `(K, K₀)`, `K = F ∪ CA`, with contractible `K₀`. The classes together with the unit
restrict to a basis of `H^*(K; k)`; so `H^*(K; k)` is free, `H_*(K; k)` is free of finite type
(`TopComb.isTorsionFree_singularHomology`), and the Künneth theorem applies to `S × K`.
T. tom Dieck, *Transformation Groups*, III.(1.14), p. 181.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Set TopCat

namespace TopComb.IntegralLerayHirsch

open ConePair

section Absolute

variable {k : Type} [CommRing k] (N : ModuleCat.{0} k) {ι : ℕ → Type} [∀ p, Fintype (ι p)]

/-- **The absolute Leray–Hirsch map** of a map `g : E ⟶ Y` and classes `c p i ∈ Hᵖ(E; k)` in
degree `m`: `(a_{p,q,i}) ↦ ∑ g^*a_{p,q,i} ⌣ c p i`. -/
def absLerayHirsch (E : TopCat.{0}) {Y : TopCat.{0}} (g : E ⟶ Y)
    (c : ∀ p, ι p → E.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) p) (m : ℕ) :
    LHSource N (ι := ι) Y m →ₗ[k] E.singularCohomology (ModuleCat.of k k) k N m :=
  ∑ j : LHIndex ι m, (E.singularCup k (λ_ (𝟙_ (ModuleCat.{0} k))).inv (ρ_ N).hom j.1.1.2
      j.1.1.1 m j.add_eq).flip (c j.1.1.1 j.2) ∘ₗ
    (TopCat.singularCohomologyMap g j.1.1.2).hom ∘ₗ LinearMap.proj j

theorem absLerayHirsch_apply (E : TopCat.{0}) {Y : TopCat.{0}} (g : E ⟶ Y)
    (c : ∀ p, ι p → E.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) p) (m : ℕ)
    (a : LHSource N (ι := ι) Y m) :
    absLerayHirsch N E g c m a = ∑ j : LHIndex ι m, E.singularCup k (λ_ (𝟙_ (ModuleCat.{0} k))).inv
      (ρ_ N).hom j.1.1.2 j.1.1.1 m j.add_eq (TopCat.singularCohomologyMap g j.1.1.2 (a j))
      (c j.1.1.1 j.2) := by
  simp [absLerayHirsch]

variable {N}

/-- The Leray–Hirsch map of a pair followed by the map to absolute cohomology is the absolute
Leray–Hirsch map of the images of the classes. -/
theorem singularCohomologyπ_pairLerayHirsch (P : TopPair.{0}) {Y : TopCat.{0}} (g : P.fst ⟶ Y)
    (c : ∀ p, ι p → P.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) p) (m : ℕ)
    (a : LHSource N (ι := ι) Y m) :
    P.singularCohomologyπ (ModuleCat.of k k) k N m (pairLerayHirsch N P g c m a) =
      absLerayHirsch N P.fst g
        (fun p i ↦ P.singularCohomologyπ (ModuleCat.of k k) k (ModuleCat.of k k) p (c p i)) m
        a := by
  rw [pairLerayHirsch_apply, map_sum, absLerayHirsch_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [TopPair.pullbackCup_apply, TopPair.singularCohomologyπ_singularCup]
  -- The coefficient objects `𝟙_ (ModuleCat k)` and `ModuleCat.of k k` agree after unfolding.
  rfl

omit [∀ p, Fintype (ι p)] in
/-- If `H_*(F; k)` is finitely generated and `H^*(F; k)` has a basis in every degree, `H_*(F; k)` is
projective. -/
theorem projective_singularHomology [IsDomain k] [IsPrincipalIdealRing k] (F : TopCat.{0})
    (hF : ∀ p, Module.Finite k (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} k) p).obj
      (ModuleCat.of k k)).obj F))
    (b : ∀ p, ι p → F.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) p)
    (hb : ∀ p, LinearIndependent k (b p) ∧ ⊤ ≤ Submodule.span k (Set.range (b p))) (p : ℕ) :
    Projective (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} k) p).obj
      (ModuleCat.of k k)).obj F) := by
  have := hF p
  have hfree := Module.Free.of_basis (Module.Basis.mk (hb (p + 1)).1 (hb (p + 1)).2)
  have := isTorsionFree_singularHomology (k := k) F p fun a y ha hy ↦
    (smul_eq_zero.1 hy).resolve_left ha
  have := Module.free_iff_isTorsionFree.2 this
  exact (IsProjective.iff_projective _).1 (Module.Projective.of_free (R := k)
    (P := ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} k) p).obj
      (ModuleCat.of k k)).obj F))

/-- **The Leray–Hirsch theorem for a product with fibrewise basis classes**, absolute form:
TauCeti's `TopCat.lerayHirschProdOfClasses_bijective` for the map `absLerayHirsch` of the projection
`S' × F → S'`. -/
theorem bijective_absLerayHirsch_prod [IsDomain k] [IsPrincipalIdealRing k] (S' F : TopCat.{0})
    (s₀ : S')
    (c : ∀ p, ι p → (S' ⊗ F).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) p)
    (hF : ∀ p, Module.Finite k (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} k) p).obj
      (ModuleCat.of k k)).obj F))
    (hc : ∀ (x : S') (p : ℕ),
      LinearIndependent k (fun i ↦ TopCat.singularCohomologyMap (prodFiberInclusion S' F x) p
        (c p i)) ∧
      ⊤ ≤ Submodule.span k (Set.range fun i ↦
        TopCat.singularCohomologyMap (prodFiberInclusion S' F x) p (c p i))) (m : ℕ) :
    Function.Bijective (absLerayHirsch (ModuleCat.of k k) (S' ⊗ F) (fst S' F) c m) := by
  classical
  have (p : ℕ) : Projective (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} k) p).obj
      (𝟙_ (ModuleCat.{0} k))).obj F) := projective_singularHomology F hF _ (hc s₀) p
  have hT := TopCat.lerayHirschProdOfClasses_bijective S' m c (fun _ _ ↦ inferInstance)
    (fun p _ ↦ hF p) hc
  have heq : ⇑(absLerayHirsch (ModuleCat.of k k) (S' ⊗ F) (fst S' F) c m) =
      ⇑(TopCat.lerayHirschProdOfClasses S' F m c) ∘
        (DirectSum.linearEquivFunOnFintype k (LHIndex ι m) fun j ↦
          S'.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) j.1.1.2).symm := by
    suffices h : ∀ (j : LHIndex ι m) (x : S'.singularCohomology (ModuleCat.of k k) k
        (ModuleCat.of k k) j.1.1.2), absLerayHirsch (ModuleCat.of k k) (S' ⊗ F) (fst S' F) c m
          (Pi.single j x) = TopCat.lerayHirschProdOfClasses S' F m c
            ((DirectSum.linearEquivFunOnFintype k (LHIndex ι m) fun j ↦
              S'.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) j.1.1.2).symm
              (Pi.single j x)) by
      funext a
      rw [← Finset.univ_sum_single a, map_sum, Function.comp_apply, map_sum, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ h j (a j)
    intro j x
    rw [DirectSum.linearEquivFunOnFintype_symm_single]
    obtain ⟨⟨⟨p, q⟩, hpq⟩, i⟩ := j
    refine Eq.trans ?_ (TopCat.lerayHirschProdOfClasses_lof S' F m c p q hpq i x).symm
    rw [absLerayHirsch_apply, Finset.sum_eq_single ⟨⟨(p, q), hpq⟩, i⟩
      (fun b _ hb ↦ by rw [Pi.single_eq_of_ne hb, map_zero, map_zero, LinearMap.zero_apply])
      (by simp), Pi.single_eq_same, unitors_equal]
    rfl
  rw [heq]
  exact hT.comp (LinearEquiv.bijective _)

end Absolute

variable {k : Type} [CommRing k]

/-! ### Pairs whose subspace has extendable cohomology -/

section Extendable

variable (P : TopPair.{0})
  (hP : ∀ q, Function.Surjective (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
    (M := ModuleCat.of k k) P.map q))

theorem exists_singularCohomologyπ_eq {n : ℕ}
    (y : P.fst.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n)
    (hy : TopCat.singularCohomologyMap P.map n y = 0) :
    ∃ x, P.singularCohomologyπ (ModuleCat.of k k) k (ModuleCat.of k k) n x = y :=
  ((ShortComplex.moduleCat_exact_iff _).1
    (P.singularCohomology_exact_space (ModuleCat.of k k) k (ModuleCat.of k k) n)) y hy

theorem singularCohomologyMap_map_singularCohomologyπ {n : ℕ}
    (x : P.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n) :
    TopCat.singularCohomologyMap P.map n
      (P.singularCohomologyπ (ModuleCat.of k k) k (ModuleCat.of k k) n x) = 0 :=
  ConcreteCategory.congr_hom
    (P.singularCohomologyπ_comp_singularCohomologyMap (ModuleCat.of k k) k (ModuleCat.of k k) n) x

include hP in
/-- If all classes of the subspace extend, then `H^*(X, A) → H^*(X)` is injective. -/
theorem injective_singularCohomologyπ (n : ℕ) :
    Function.Injective (P.singularCohomologyπ (ModuleCat.of k k) k (ModuleCat.of k k) n) := by
  cases n with
  | zero =>
    exact (ModuleCat.mono_iff_injective _).1 inferInstance
  | succ n =>
    refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
    obtain ⟨z, rfl⟩ := ((ShortComplex.moduleCat_exact_iff _).1
      (P.singularCohomology_exact_relative (ModuleCat.of k k) k (ModuleCat.of k k) n (n + 1))) x hx
    obtain ⟨y, rfl⟩ := hP n z
    exact ConcreteCategory.congr_hom (P.singularCohomologyMap_comp_singularCohomologyδ
      (ModuleCat.of k k) k (ModuleCat.of k k) n (n + 1)) y

end Extendable

/-! ### The classes with the unit class -/

/-- The index set `ι` with one additional index in degree zero. -/
abbrev WithUnit (ι : ℕ → Type) (p : ℕ) : Type := ι p ⊕ ULift.{0} (PLift (p = 0))

/-- The unit class, in a degree that is zero. -/
def unitClass (X : TopCat.{0}) {p : ℕ} (h : p = 0) :
    X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) p :=
  h ▸ (X.singularCohomologyZeroOne (k := k))

theorem singularCohomologyMap_unitClass {X Y : TopCat.{0}} (f : X ⟶ Y) {p : ℕ} (h : p = 0) :
    TopCat.singularCohomologyMap f p (unitClass (k := k) Y h) = unitClass X h := by
  subst h
  exact TauCeti.singularCohomologyMap_singularCohomologyZeroOne f

/-- The images of classes of a pair in absolute cohomology, together with the unit class. -/
def withUnit (P : TopPair.{0}) {ι : ℕ → Type}
    (c : ∀ p, ι p → P.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) p) (p : ℕ) :
    WithUnit ι p → P.fst.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) p :=
  Sum.elim (fun i ↦ P.singularCohomologyπ (ModuleCat.of k k) k (ModuleCat.of k k) p (c p i))
    fun h ↦ unitClass P.fst h.down.down

/-- For a pair `(X, C)` with contractible `C` a basis of `Hᵖ(X, C; k)` and the unit class form a
basis of `Hᵖ(X; k)`. -/
theorem basis_withUnit [IsDomain k] {X : TopCat.{0}} (C : Set X) [ContractibleSpace C]
    {ι : ℕ → Type}
    (b : ∀ p, ι p → (TopPair.ofSubset C).singularCohomology (ModuleCat.of k k) k
      (ModuleCat.of k k) p) (p : ℕ)
    (hb : LinearIndependent k (b p) ∧ ⊤ ≤ Submodule.span k (range (b p))) :
    LinearIndependent k (withUnit (TopPair.ofSubset C) b p) ∧
      ⊤ ≤ Submodule.span k (range (withUnit (TopPair.ofSubset C) b p)) := by
  have hC : ContractibleSpace (TopPair.ofSubset C).snd := ‹_›
  let P := TopPair.ofSubset C
  let x₀ : P.snd := Classical.arbitrary C
  have hzero (y : P.snd.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) 0) :
      y = TauCeti.singularCohomologyZeroEval x₀ y • unitClass P.snd rfl :=
    TauCeti.eq_singularCohomologyZeroEval_smul_singularCohomologyZeroOne x₀ y
  have hpos {q : ℕ} (hq : q ≠ 0)
      (y : P.snd.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) q) : y = 0 :=
    (ModuleCat.subsingleton_of_isZero (TauCeti.isZero_singularCohomology_of_contractibleSpace
      (ModuleCat.of k k) k (ModuleCat.of k k) P.snd hq)).elim _ _
  have hs (q : ℕ) : Function.Surjective (TopCat.singularCohomologyMap (R := ModuleCat.of k k)
      (k := k) (M := ModuleCat.of k k) P.map q) := fun y ↦ by
    rcases eq_or_ne q 0 with rfl | hq
    · refine ⟨TauCeti.singularCohomologyZeroEval x₀ y • unitClass P.fst rfl, ?_⟩
      rw [map_smul, singularCohomologyMap_unitClass]
      exact (hzero y).symm
    · exact ⟨0, (map_zero _).trans (hpos hq y).symm⟩
  let π := (P.singularCohomologyπ (ModuleCat.of k k) k (ModuleCat.of k k) p).hom
  have hπ : Function.Injective π := injective_singularCohomologyπ P hs p
  have hspan (x) : π x ∈ Submodule.span k (range (withUnit P b p)) := by
    have h₁ : x ∈ Submodule.span k (range (b p)) := hb.2 trivial
    have h₂ := Submodule.mem_map_of_mem (f := π) h₁
    rw [Submodule.map_span] at h₂
    refine Submodule.span_mono ?_ h₂
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨Sum.inl i, rfl⟩
  constructor
  · refine LinearIndependent.sum_type (hb.1.map' π (LinearMap.ker_eq_bot.2 hπ)) ?_ ?_
    · rcases eq_or_ne p 0 with rfl | hp
      · have : Unique (ULift.{0} (PLift (0 = 0))) := ⟨⟨⟨⟨rfl⟩⟩⟩, fun _ ↦ rfl⟩
        refine LinearIndependent.of_comp (TauCeti.singularCohomologyZeroEval (P.map x₀)) ?_
        refine LinearIndependent.of_subsingleton default fun h ↦ one_ne_zero (α := k) ?_
        exact (TauCeti.singularCohomologyZeroEval_singularCohomologyZeroOne _).symm.trans h
      · have : IsEmpty (ULift.{0} (PLift (p = 0))) := ⟨fun h ↦ hp h.down.down⟩
        exact linearIndependent_empty_type
    · refine Submodule.disjoint_def.2 fun y hy hy' ↦ ?_
      have h₁ : TopCat.singularCohomologyMap P.map p y = 0 := by
        refine Submodule.span_induction (p := fun y _ ↦
          TopCat.singularCohomologyMap P.map p y = 0) ?_ (map_zero _) ?_ ?_ hy
        · rintro _ ⟨i, rfl⟩
          exact singularCohomologyMap_map_singularCohomologyπ P _
        · intro a b _ _ ha hb
          rw [map_add, ha, hb, add_zero]
        · intro r a _ ha
          rw [map_smul, ha, smul_zero]
      rcases eq_or_ne p 0 with rfl | hp
      · have : Unique (ULift.{0} (PLift (0 = 0))) := ⟨⟨⟨⟨rfl⟩⟩⟩, fun _ ↦ rfl⟩
        rw [range_unique] at hy'
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hy'
        have h₂ : r • unitClass (k := k) P.snd rfl = 0 := by
          rw [← h₁, map_smul]
          exact congrArg (r • ·) (singularCohomologyMap_unitClass P.map rfl).symm
        have h₃ := congrArg (TauCeti.singularCohomologyZeroEval x₀) h₂
        have h₄ : TauCeti.singularCohomologyZeroEval x₀ (unitClass (k := k) P.snd rfl) = 1 :=
          TauCeti.singularCohomologyZeroEval_singularCohomologyZeroOne x₀
        rw [map_smul, map_zero, h₄, smul_eq_mul, mul_one] at h₃
        rw [h₃, zero_smul]
      · have : IsEmpty (ULift.{0} (PLift (p = 0))) := ⟨fun h ↦ hp h.down.down⟩
        rw [range_eq_empty, Submodule.span_empty] at hy'
        exact (Submodule.mem_bot k).1 hy'
  · intro y _
    rcases eq_or_ne p 0 with rfl | hp
    · let r := TauCeti.singularCohomologyZeroEval x₀ (TopCat.singularCohomologyMap P.map 0 y)
      obtain ⟨x, hx⟩ := exists_singularCohomologyπ_eq P (y - r • unitClass P.fst rfl) (by
        rw [map_sub, map_smul, singularCohomologyMap_unitClass, sub_eq_zero]
        exact hzero _)
      rw [← sub_add_cancel y (r • unitClass P.fst rfl), ← hx]
      exact add_mem (hspan x) (Submodule.smul_mem _ _
        (Submodule.subset_span ⟨Sum.inr ⟨⟨rfl⟩⟩, rfl⟩))
    · obtain ⟨x, rfl⟩ := exists_singularCohomologyπ_eq P y (hpos hp _)
      exact hspan x

/-! ### Products -/

section Product

variable [IsDomain k] [IsPrincipalIdealRing k]

variable {ι : ℕ → Type} [∀ p, Fintype (ι p)] (S : TopCat.{0}) {F : TopCat.{0}} (A : Set F)

/-- The projection `S × F ⟶ S` as a map from the ambient space of `S × (F, A)`. -/
abbrev prodPairProj : (prodPair S A).fst ⟶ S := TopCat.ofHom (ContinuousMap.fst : C(S × F, S))

omit [∀ p, Fintype (ι p)] [IsDomain k] [IsPrincipalIdealRing k] in
theorem lhSourceMap_id (Y : TopCat.{0}) (N : ModuleCat.{0} k) (m : ℕ)
    (a : LHSource N (ι := ι) Y m) : lhSourceMap N (𝟙 Y) m a = a :=
  funext fun j ↦ by rw [lhSourceMap_apply, TopCat.singularCohomologyMap_id]; rfl

omit [IsDomain k] [IsPrincipalIdealRing k] in
/-- The Leray–Hirsch maps of two pairs over the same base related by a map of pairs that induces an
isomorphism in cohomology. -/
theorem bijective_pairLerayHirsch_iff_of_isIso_map (N : ModuleCat.{0} k) {P P' : TopPair.{0}}
    (φ : P ⟶ P') {Y : TopCat.{0}} (g : P.fst ⟶ Y) (g' : P'.fst ⟶ Y)
    (hg : TopPair.Hom.fst φ ≫ g' = g) (m : ℕ)
    (hφ : IsIso (TopPair.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := N) φ m))
    (c : ∀ p, ι p → P'.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) p) :
    Function.Bijective (pairLerayHirsch N P g
        (fun p i ↦ TopPair.singularCohomologyMap φ p (c p i)) m) ↔
      Function.Bijective (pairLerayHirsch N P' g' c m) := by
  have hc : ⇑(pairLerayHirsch N P g (fun p i ↦ TopPair.singularCohomologyMap φ p (c p i)) m) =
      TopPair.singularCohomologyMap φ m ∘ pairLerayHirsch N P' g' c m := funext fun a ↦ by
    have := pairLerayHirsch_naturality φ g g' (𝟙 Y) (by rw [hg, Category.comp_id]) c m a
    rwa [lhSourceMap_id] at this
  rw [hc]
  exact Function.Bijective.of_comp_iff' ((ConcreteCategory.isIso_iff_bijective _).1 hφ) _

omit [IsDomain k] [IsPrincipalIdealRing k] in
/-- Transport of a basis along two bijective linear maps. -/
theorem basis_of_bijective_of_bijective {V V' W κ : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup V'] [Module k V'] [AddCommGroup W] [Module k W] (f : V →ₗ[k] W) (f' : V' →ₗ[k] W)
    (hf : Function.Bijective f) (hf' : Function.Bijective f') {v : κ → V} {v' : κ → V'}
    (h : ∀ i, f (v i) = f' (v' i))
    (hv : LinearIndependent k v ∧ ⊤ ≤ Submodule.span k (range v)) :
    LinearIndependent k v' ∧ ⊤ ≤ Submodule.span k (range v') := by
  let e : V ≃ₗ[k] V' := (LinearEquiv.ofBijective f hf).trans (LinearEquiv.ofBijective f' hf').symm
  have he : v' = e ∘ v := funext fun i ↦
    ((LinearEquiv.ofBijective f' hf').symm_apply_eq.2 (h i)).symm
  rw [he]
  refine ⟨hv.1.map' e.toLinearMap (LinearMap.ker_eq_bot.2 e.injective), ?_⟩
  have h₁ := Submodule.map_span e.toLinearMap (range v)
  rw [← range_comp] at h₁
  change ⊤ ≤ Submodule.span k (range (e.toLinearMap ∘ v))
  rw [← h₁, eq_top_iff.2 hv.2, Submodule.map_top, LinearMap.range_eq_top.2 e.surjective]

/-- **The Leray–Hirsch theorem for `S × (X, C)` with contractible `C`.** -/
theorem bijective_pairLerayHirsch_prodPair_of_contractible {X : TopCat.{0}} (C : Set X)
    [ContractibleSpace C] (S : TopCat.{0})
    (hX : ∀ p, Module.Finite k (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} k) p).obj
      (ModuleCat.of k k)).obj X))
    (c : ∀ p, ι p → (prodPair S C).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) p)
    (hc : ∀ (x : S) (p : ℕ),
      LinearIndependent k (fun i ↦ TopPair.singularCohomologyMap (fiberIncl x C) p (c p i)) ∧
        ⊤ ≤ Submodule.span k (range fun i ↦
          TopPair.singularCohomologyMap (fiberIncl x C) p (c p i))) (m : ℕ) :
    Function.Bijective (pairLerayHirsch (ModuleCat.of k k) (prodPair S C) (prodPairProj S C) c
      m) := by
  let P := prodPair S C
  let x₀ : C := Classical.arbitrary C
  -- the projection `S × C → S` is a homotopy equivalence
  let q : P.snd ⟶ S := P.map ≫ prodPairProj S C
  have hq (n : ℕ) : IsIso (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
      (M := ModuleCat.of k k) q n) := by
    let H : ((Prod.snd ⁻¹' C : Set (S × X)) : Type) ≃ₜ S × C :=
      { toFun := fun p ↦ (p.1.1, ⟨p.1.2, p.2⟩)
        invFun := fun p ↦ ⟨(p.1, p.2.1), p.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    let e : ContinuousMap.HomotopyEquiv ((Prod.snd ⁻¹' C : Set (S × X)) : Type) S :=
      (H.toHomotopyEquiv.trans ((ContinuousMap.HomotopyEquiv.refl S).prodCongr
        (ContractibleSpace.hequiv C PUnit.{1}).some)).trans
          (Homeomorph.prodPUnit S).toHomotopyEquiv
    exact e.isIso_singularCohomologyMap (ModuleCat.of k k) k (ModuleCat.of k k) n
  have hq' (n : ℕ) : Function.Bijective (TopCat.singularCohomologyMap (R := ModuleCat.of k k)
      (k := k) (M := ModuleCat.of k k) q n) := (ConcreteCategory.isIso_iff_bijective _).1 (hq n)
  have hs (n : ℕ) : Function.Surjective (TopCat.singularCohomologyMap (R := ModuleCat.of k k)
      (k := k) (M := ModuleCat.of k k) P.map n) := fun y ↦ by
    obtain ⟨z, rfl⟩ := (hq' n).2 y
    refine ⟨TopCat.singularCohomologyMap (prodPairProj S C) n z, ?_⟩
    rw [← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp]
  have hinj := injective_singularCohomologyπ P hs m
  -- the absolute theorem for `S × X`
  let c' : ∀ p, WithUnit ι p → P.fst.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) p :=
    withUnit P c
  let Φ := absLerayHirsch (ModuleCat.of k k) P.fst (prodPairProj S C) c' m
  -- the part of the classes `c` and the part of the unit
  let lft (a : LHSource (ModuleCat.of k k) (ι := WithUnit ι) S m) :
      LHSource (ModuleCat.of k k) (ι := ι) S m := fun j ↦ a ⟨j.1, Sum.inl j.2⟩
  let j₀ : LHIndex (WithUnit ι) m := ⟨⟨(0, m), zero_add m⟩, Sum.inr ⟨⟨rfl⟩⟩⟩
  have hΦ (a : LHSource (ModuleCat.of k k) (ι := WithUnit ι) S m) :
      Φ a = P.singularCohomologyπ (ModuleCat.of k k) k (ModuleCat.of k k) m
        (pairLerayHirsch (ModuleCat.of k k) P (prodPairProj S C) c m (lft a)) +
          TopCat.singularCohomologyMap (prodPairProj S C) m (a j₀) := by
    have h₁ : absLerayHirsch (ModuleCat.of k k) P.fst (prodPairProj S C) c' m a = _ :=
      absLerayHirsch_apply _ _ _ _ _ _
    rw [singularCohomologyπ_pairLerayHirsch]
    refine h₁.trans ?_
    rw [absLerayHirsch_apply, Fintype.sum_sigma, Fintype.sum_sigma]
    simp only [Fintype.sum_sum_type]
    rw [Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) rfl ?_
    rw [Finset.sum_eq_single (⟨(0, m), zero_add m⟩ : {pq : ℕ × ℕ // pq.1 + pq.2 = m})
      (fun pq _ hpq ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)]
    · have : Unique (ULift.{0} (PLift (0 = 0))) := ⟨⟨⟨⟨rfl⟩⟩⟩, fun _ ↦ rfl⟩
      rw [Fintype.sum_unique]
      have h₂ := P.fst.singularCup_singularCohomologyZeroOne_right (k := k) (add_zero m)
        (TopCat.singularCohomologyMap (prodPairProj S C) m (a j₀))
      refine Eq.trans ?_ h₂
      rw [unitors_equal]
      rfl
    · have : IsEmpty (ULift.{0} (PLift (pq.1.1 = 0))) := ⟨fun h ↦ hpq (Subtype.ext (Prod.ext
        h.down.down (by have := pq.2; have := h.down.down; simp only at *; omega)))⟩
      exact Fintype.sum_empty _
  rcases isEmpty_or_nonempty S with hS | ⟨⟨s₀⟩⟩
  · have h₁ (n : ℕ) : Subsingleton (S.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k)
      n) := ModuleCat.subsingleton_of_isZero
        (TauCeti.isZero_singularCohomology_of_isEmpty _ _ _ _ n)
    have h₂ : IsEmpty P.fst := ⟨fun p : S × X ↦ hS.elim p.1⟩
    have h₃ : Subsingleton (P.fst.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) m) :=
      ModuleCat.subsingleton_of_isZero (TauCeti.isZero_singularCohomology_of_isEmpty _ _ _ _ m)
    have h₄ : Subsingleton (P.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) m) :=
      hinj.subsingleton
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  have hfib (x : S) (p : ℕ) : (fun i ↦ TopCat.singularCohomologyMap (prodFiberInclusion S X x) p
      (c' p i)) = withUnit (TopPair.ofSubset C)
        (fun p i ↦ TopPair.singularCohomologyMap (fiberIncl x C) p (c p i)) p := by
    have hx : prodFiberInclusion S X x = TopPair.Hom.fst (fiberIncl x C) :=
      TopCat.ext fun y ↦ (prodFiberInclusion_apply S X x y).trans (fiberIncl_fst_apply x C y).symm
    funext i
    rw [hx]
    rcases i with i | h
    · exact ConcreteCategory.congr_hom (TopPair.singularCohomologyπ_naturality
        (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k k) (fiberIncl x C) p) (c p i)
    · exact singularCohomologyMap_unitClass _ h.down.down
  have hbas (x : S) (p : ℕ) := basis_withUnit C
    (fun p i ↦ TopPair.singularCohomologyMap (fiberIncl x C) p (c p i)) p (hc x p)
  have hbij : Function.Bijective Φ :=
    bijective_absLerayHirsch_prod S X s₀ c' hX (fun x p ↦ by
      have h := hbas x p
      rw [← hfib x p] at h
      exact h) m
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun a ha ↦ ?_
    let a' : LHSource (ModuleCat.of k k) (ι := WithUnit ι) S m := fun j ↦
      match j with
      | ⟨pq, Sum.inl i⟩ => a ⟨pq, i⟩
      | ⟨_, Sum.inr _⟩ => 0
    have h₁ : Φ a' = 0 := by
      rw [hΦ]
      have h₂ : lft a' = a := rfl
      have h₃ : a' j₀ = 0 := rfl
      rw [h₂, h₃, ha, map_zero, map_zero, add_zero]
    have h₂ : a' = 0 := hbij.1 (h₁.trans (map_zero Φ).symm)
    exact funext fun j ↦ congrFun h₂ ⟨j.1, Sum.inl j.2⟩
  · intro y
    obtain ⟨a, ha⟩ := hbij.2 (P.singularCohomologyπ (ModuleCat.of k k) k (ModuleCat.of k k) m y)
    rw [hΦ] at ha
    have h₁ : a j₀ = 0 := by
      refine (hq' m).1 ?_
      have h₂ := congrArg (TopCat.singularCohomologyMap P.map m) ha
      rw [map_add, singularCohomologyMap_map_singularCohomologyπ,
        singularCohomologyMap_map_singularCohomologyπ, zero_add] at h₂
      rw [map_zero, ← h₂, ← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp]
    rw [h₁, map_zero, add_zero] at ha
    exact ⟨lft a, hinj ha⟩

variable (k) in
/-- The relative homology `H_p(F, A; k)` is finitely generated in every degree `p`. -/
def HasFiniteHomology : Prop :=
  ∀ p, Module.Finite k ((TopPair.ofSubset A).singularHomology (C := ModuleCat.{0} k)
    (ModuleCat.of k k) p)

/-- **The relative Leray–Hirsch theorem for a product.** Let `A` be a subspace of `F` such that
`H_*(F, A; k)` is finitely generated in every degree, and let `c p i ∈ Hᵖ(S × F, S × A; k)` be
finitely many classes in every degree whose restrictions to the fibre pairs `{x} × (F, A)` form
bases of `H^*(F, A; k)`. Then the Leray–Hirsch map `∏_{p + q = m} ∏_i H^q(S; k) → Hᵐ(S × F, S × A;
k)` is bijective. -/
theorem bijective_pairLerayHirsch_prodPair (hA : HasFiniteHomology k A)
    (c : ∀ p, ι p → (prodPair S A).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) p)
    (hc : ∀ (x : S) (p : ℕ),
      LinearIndependent k (fun i ↦ TopPair.singularCohomologyMap (fiberIncl x A) p (c p i)) ∧
        ⊤ ≤ Submodule.span k (range fun i ↦
          TopPair.singularCohomologyMap (fiberIncl x A) p (c p i))) (m : ℕ) :
    Function.Bijective (pairLerayHirsch (ModuleCat.of k k) (prodPair S A) (prodPairProj S A) c
      m) := by
  let r := prodPairMap S (awayProj A) mapsTo_awayProj
  let e := prodPairMap S (awayIncl A) (mapsTo_awayIncl A)
  have hr (n : ℕ) := isIso_toBase A S k (ModuleCat.of k k) n
  have he (n : ℕ) := isIso_toCone A S k (ModuleCat.of k k) n
  have hr' (n : ℕ) := (ConcreteCategory.isIso_iff_bijective _).1
    (isIso_ofSubsetMap_of_prod (awayProj A) mapsTo_awayProj k (ModuleCat.of k k) n
      (isIso_toBase A _ k _ n))
  have he' (n : ℕ) := (ConcreteCategory.isIso_iff_bijective _).1
    (isIso_ofSubsetMap_of_prod (awayIncl A) (mapsTo_awayIncl A) k (ModuleCat.of k k) n
      (isIso_toCone A _ k _ n))
  choose c' hc' using fun (p : ℕ) (i : ι p) ↦ ((ConcreteCategory.isIso_iff_bijective _).1 (he p)).2
    (TopPair.singularCohomologyMap r p (c p i))
  have h₁ := bijective_pairLerayHirsch_prodPair_of_contractible (tip A) S
    (fun p ↦ have := hA p; finite_singularHomology_cone A p) c' (fun x p ↦ by
    refine basis_of_bijective_of_bijective
      (TopPair.singularCohomologyMap (TopPair.ofSubsetMap (awayProj A) mapsTo_awayProj) p).hom
      (TopPair.singularCohomologyMap (TopPair.ofSubsetMap (awayIncl A) (mapsTo_awayIncl A)) p).hom
      (hr' p) (he' p) (fun i ↦ ?_) (hc x p)
    refine (TopPair.singularCohomologyMap_comp_apply _ _ p _).symm.trans (Eq.trans ?_
      (TopPair.singularCohomologyMap_comp_apply _ _ p _))
    rw [← fiberIncl_comp_prodPairMap, ← fiberIncl_comp_prodPairMap,
      TopPair.singularCohomologyMap_comp_apply, TopPair.singularCohomologyMap_comp_apply, hc']) m
  have hpr : TopPair.Hom.fst r ≫ prodPairProj S A = TopPair.Hom.fst e ≫ prodPairProj S (tip A) :=
    TopCat.ext fun p ↦ by
      have h₁ : TopPair.Hom.fst r p = _ := prodPairMap_fst_apply S (awayProj A) mapsTo_awayProj p
      have h₂ : TopPair.Hom.fst e p = _ := prodPairMap_fst_apply S (awayIncl A)
        (mapsTo_awayIncl A) p
      rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, h₁, h₂]
      rfl
  have h₂ := (bijective_pairLerayHirsch_iff_of_isIso_map (ModuleCat.of k k) e _
    (prodPairProj S (tip A)) rfl m (he m) c').2 h₁
  have h₃ : (fun p i ↦ TopPair.singularCohomologyMap e p (c' p i)) =
      fun p i ↦ TopPair.singularCohomologyMap r p (c p i) := funext fun p ↦ funext fun i ↦ hc' p i
  rw [h₃] at h₂
  exact (bijective_pairLerayHirsch_iff_of_isIso_map (ModuleCat.of k k) r _ (prodPairProj S A) hpr m
    (hr m) c).1 h₂

omit [IsDomain k] [IsPrincipalIdealRing k] in
theorem isIso_singularCohomologyMap_of_isIso {X Y : TopCat.{0}} (f : X ⟶ Y) [IsIso f] (n : ℕ) :
    IsIso (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k k)
      f n) :=
  ((TauCeti.singularCohomologyFunctor (ModuleCat.of k k) k (ModuleCat.of k k) n).mapIso
    (asIso f).op).isIso_hom

section Chart

variable {A} {E Y : TopCat.{0}} {π : E ⟶ Y} {Z : Set E} {T : Set Y} (C : PairChart A π Z T)

omit [IsDomain k] [IsPrincipalIdealRing k] in
theorem isIso_pairMap (n : ℕ) : IsIso (TopPair.singularCohomologyMap (R := ModuleCat.of k k)
    (k := k) (M := ModuleCat.of k k) C.pairMap n) := by
  have h₁ : IsIso (TopPair.Hom.fst C.pairMap) :=
    (isoOfHomeo (X := TopCat.of (C.base × F)) (Y := TopCat.of ↥(π ⁻¹' T)) C.total).isIso_hom
  have h₂ : IsIso (TopPair.Hom.snd C.pairMap) :=
    (isoOfHomeo (X := TopCat.of (Prod.snd ⁻¹' A : Set (C.base × F)))
      (Y := TopCat.of ↥(π ⁻¹' T ∩ Z)) C.sub).isIso_hom
  exact TopPair.isIso_singularCohomologyMap_of_forall_isIso _
    (fun m ↦ isIso_singularCohomologyMap_of_isIso _ m)
    (fun m ↦ isIso_singularCohomologyMap_of_isIso _ m) n

/-- The Leray–Hirsch map over the domain of a chart. -/
theorem bijective_chart (hA : HasFiniteHomology k A)
    (c : ∀ p, ι p → (TopPair.ofSubset Z).singularCohomology (ModuleCat.of k k) k
      (ModuleCat.of k k) p)
    (hc : ∀ (x : C.base) (p : ℕ),
      LinearIndependent k (fun i ↦ TopPair.singularCohomologyMap (C.fiber x) p (c p i)) ∧
        ⊤ ≤ Submodule.span k (range fun i ↦
          TopPair.singularCohomologyMap (C.fiber x) p (c p i))) (q : ℕ) :
    Function.Bijective (lerayHirschRestrict (ModuleCat.of k k) π Z T c q) := by
  let g : (prodPair C.base A).fst ⟶ TopCat.of T :=
    prodPairProj C.base A ≫ (isoOfHomeo C.baseHomeo).hom
  refine (bijective_pairLerayHirsch_iff_of_isIso_map (ModuleCat.of k k) C.pairMap g
    (restrictPreimageHom π Z T) (TopCat.ext fun z ↦ Subtype.ext (C.proj z)) q
      (isIso_pairMap C q) _).1 ?_
  let c₁ : ∀ p, ι p → (prodPair C.base A).singularCohomology (ModuleCat.of k k) k
      (ModuleCat.of k k) p := fun p i ↦ TopPair.singularCohomologyMap C.pairMap p
    (TopPair.singularCohomologyMap (restrictPreimagePairMap π Z T) p (c p i))
  have h₁ := (bijective_pairLerayHirsch_iff_of_isIso (M := ModuleCat.of k k)
    (𝟙 (prodPair C.base A)) (g := prodPairProj C.base A) (g' := g) (isoOfHomeo C.baseHomeo).hom
    (Category.id_comp _) c₁ q).1
  refine h₁ ?_
  have h₂ : (fun p i ↦ TopPair.singularCohomologyMap (𝟙 (prodPair C.base A)) p (c₁ p i)) = c₁ :=
    funext fun p ↦ funext fun i ↦ by
      rw [TopPair.singularCohomologyMap_id]
      rfl
  rw [h₂]
  refine bijective_pairLerayHirsch_prodPair C.base A hA c₁ (fun x p ↦ ?_) q
  have h₃ : (fun i ↦ TopPair.singularCohomologyMap (fiberIncl x A) p (c₁ p i)) =
      fun i ↦ TopPair.singularCohomologyMap (C.fiber x) p (c p i) := funext fun i ↦ by
    rw [← C.fiberIncl_comp_pairMap x, TopPair.singularCohomologyMap_comp_apply,
      TopPair.singularCohomologyMap_comp_apply]
  rw [h₃]
  exact hc x p

end Chart

end Product

end TopComb.IntegralLerayHirsch
