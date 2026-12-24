module

public import TopComb.TransformationGroups.ExercisesIIIGermChains
public import TopComb.TransformationGroups.ExercisesIIIDimensionShifting

/-!
# The complex of germs of cochains of an equivariant family

For Exercise III.11 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic
Press, 1972), p. 168. For an equivariant family `W` (`Cech.IsEquivariantFamily`) with first
covering `W j₀` let `Cᵠ` be the group of the cochains `C_q(K(W j₀)) → M` modulo those which vanish
on some `K(W j)`, the limit of the groups of cochains of the nerves. These are `G`-modules, and
`C⁰ → C¹ → ⋯` is a complex.

* `IsEquivariantFamily.Germ`, `IsEquivariantFamily.germRep`, `IsEquivariantFamily.germD`: the
  complex;
* `IsEquivariantFamily.isZero_groupCohomology_germRep`: the modules `Cᵠ` have no cohomology in
  positive degrees, for a free action;
* `IsEquivariantFamily.exists_germD_eq`: exactness of the complex where `Ȟ(X; M) = 0`;
* `IsEquivariantFamily.exists_germD_eq_of_mem_invariants`: exactness of the complex of invariants
  where `Ȟ(X/G; M) = 0`;
-/

@[expose] public section

noncomputable section

open Set Finset Finsupp CategoryTheory Limits AbstractSimplicialComplex PreAbstractSimplicialComplex
open TopComb.Smith MulAction TauCeti
open scoped Pointwise

namespace TopComb.Cech.IsEquivariantFamily

attribute [local instance 2000] ModuleCat.instLinear ModuleCat.isModule

variable {G : Type} [Group G] {X : Type} [TopologicalSpace X] [MulAction G X] [LinearOrder X]
  {J : Type*} [Preorder J] {W : J → X → Set X} (hW : IsEquivariantFamily G W)
  (M : ModuleCat.{0} ℤ)

/-- The cochains of `K(W j)`. -/
abbrev Cochain (j : J) (q : ℕ) : Type := hW.Chain j q →ₗ[ℤ] M

variable [IsDirectedOrder J] {j₀ : J} (h₀ : ∀ j, j₀ ≤ j)

/-- The cochains of `K(W j₀)` which vanish on some `K(W j)`. -/
def nullCochain (q : ℕ) : Submodule ℤ (hW.Cochain M j₀ q) where
  carrier := {f | ∃ j, f ∘ₗ hW.res (h₀ j) q = 0}
  zero_mem' := ⟨j₀, LinearMap.zero_comp _⟩
  add_mem' := by
    rintro f g ⟨j, hf⟩ ⟨k, hg⟩
    obtain ⟨l, hjl, hkl⟩ := exists_ge_ge j k
    refine ⟨l, ?_⟩
    rw [LinearMap.add_comp, ← hW.res_comp (h₀ j) hjl, ← LinearMap.comp_assoc, hf,
      LinearMap.zero_comp, zero_add, hW.res_comp (h₀ j) hjl, ← hW.res_comp (h₀ k) hkl,
      ← LinearMap.comp_assoc, hg, LinearMap.zero_comp]
  smul_mem' := by
    rintro r f ⟨j, hf⟩
    exact ⟨j, LinearMap.ext fun x =>
      (congrArg (r • ·) (LinearMap.congr_fun hf x)).trans (zsmul_zero r)⟩

theorem mem_nullCochain {q : ℕ} {f : hW.Cochain M j₀ q} :
    f ∈ hW.nullCochain M h₀ q ↔ ∃ j, f ∘ₗ hW.res (h₀ j) q = 0 :=
  Iff.rfl

omit [IsDirectedOrder J] in
/-- A cochain vanishing on `K(W j)` vanishes on `K(W j')`, `j ≤ j'`. -/
theorem comp_res_eq_zero {j j' : J} (h : j ≤ j') {q : ℕ} {f : hW.Cochain M j₀ q}
    (hf : f ∘ₗ hW.res (h₀ j) q = 0) : f ∘ₗ hW.res (h₀ j') q = 0 := by
  rw [← hW.res_comp (h₀ j) h, ← LinearMap.comp_assoc, hf, LinearMap.zero_comp]

/-- **Germs of cochains.** -/
abbrev Germ (q : ℕ) : Type := hW.Cochain M j₀ q ⧸ hW.nullCochain M h₀ q

variable {M h₀} in
/-- The germ of a cochain. -/
abbrev germ {q : ℕ} (f : hW.Cochain M j₀ q) : hW.Germ M h₀ q := Submodule.Quotient.mk f

theorem germ_eq_iff {q : ℕ} {f g : hW.Cochain M j₀ q} :
    (hW.germ f : hW.Germ M h₀ q) = hW.germ g ↔
      ∃ j, f ∘ₗ hW.res (h₀ j) q = g ∘ₗ hW.res (h₀ j) q := by
  rw [Submodule.Quotient.eq, mem_nullCochain]
  exact exists_congr fun j => by rw [LinearMap.sub_comp, sub_eq_zero]

/-- The operator on cochains of an operator on chains. -/
def precomp {q q' : ℕ} {j : J} (T : hW.Chain j q' →ₗ[ℤ] hW.Chain j q) :
    hW.Cochain M j q →ₗ[ℤ] hW.Cochain M j q' where
  toFun f := f ∘ₗ T
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The map on germs of an operator on chains which is compatible with the restrictions. -/
def germMap {q q' : ℕ} (T : ∀ j, hW.Chain j q' →ₗ[ℤ] hW.Chain j q)
    (hT : ∀ j, T j₀ ∘ₗ hW.res (h₀ j) q' = hW.res (h₀ j) q ∘ₗ T j) :
    hW.Germ M h₀ q →ₗ[ℤ] hW.Germ M h₀ q' :=
  (hW.nullCochain M h₀ q).mapQ (hW.nullCochain M h₀ q') (hW.precomp M (T j₀)) (by
    rintro f ⟨j, hf⟩
    exact ⟨j, by
      change (f ∘ₗ T j₀) ∘ₗ _ = 0
      rw [LinearMap.comp_assoc, hT, ← LinearMap.comp_assoc, hf, LinearMap.zero_comp]⟩)

theorem germMap_germ {q q' : ℕ} (T : ∀ j, hW.Chain j q' →ₗ[ℤ] hW.Chain j q)
    (hT : ∀ j, T j₀ ∘ₗ hW.res (h₀ j) q' = hW.res (h₀ j) q ∘ₗ T j) (f : hW.Cochain M j₀ q) :
    hW.germMap M h₀ T hT (hW.germ f) = hW.germ (f ∘ₗ T j₀) :=
  rfl

/-- The coboundary on germs. -/
def germD (q : ℕ) : hW.Germ M h₀ q →ₗ[ℤ] hW.Germ M h₀ (q + 1) :=
  hW.germMap M h₀ (fun _ => RelChain.boundary ℤ q) fun j => hW.boundary_comp_res (h₀ j) q

theorem germD_germ {q : ℕ} (f : hW.Cochain M j₀ q) :
    hW.germD M h₀ q (hW.germ f) = hW.germ (f ∘ₗ RelChain.boundary ℤ q) :=
  rfl

/-- Equality of a coboundary with a germ. -/
theorem germD_germ_eq_iff {q : ℕ} {f : hW.Cochain M j₀ q} {g : hW.Cochain M j₀ (q + 1)} :
    hW.germD M h₀ q (hW.germ f) = hW.germ g ↔
      ∃ j, (f ∘ₗ RelChain.boundary ℤ q) ∘ₗ hW.res (h₀ j) (q + 1) = g ∘ₗ hW.res (h₀ j) (q + 1) :=
  hW.germ_eq_iff M h₀

/-- Vanishing of a coboundary. -/
theorem germD_germ_eq_zero_iff {q : ℕ} {f : hW.Cochain M j₀ q} :
    hW.germD M h₀ q (hW.germ f) = 0 ↔
      ∃ j, (f ∘ₗ hW.res (h₀ j) q) ∘ₗ RelChain.boundary ℤ q = 0 := by
  refine (hW.germD_germ_eq_iff M h₀ (g := 0)).trans (exists_congr fun j => ?_)
  rw [LinearMap.zero_comp, LinearMap.comp_assoc, hW.boundary_comp_res, ← LinearMap.comp_assoc]

theorem germD_germD (q : ℕ) (x : hW.Germ M h₀ q) :
    hW.germD M h₀ (q + 1) (hW.germD M h₀ q x) = 0 := by
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [germD_germ, germD_germ, LinearMap.comp_assoc, RelChain.boundary_boundary,
    LinearMap.comp_zero]
  rfl

omit [IsDirectedOrder J] in
/-- A cochain of `K(W j)` extends to `K(W j₀)`. -/
theorem comp_ret_comp_res {j : J} {q : ℕ} (g : hW.Cochain M j q) :
    (g ∘ₗ hW.ret j₀ j q) ∘ₗ hW.res (h₀ j) q = g := by
  rw [LinearMap.comp_assoc, hW.ret_comp_res, LinearMap.comp_id]

/-- **The germ `x` of a cocycle represents the class `c` of `Ȟᵠ(X; M)`.** -/
def IsGermClass {q : ℕ} (x : hW.Germ M h₀ q) (c : cohomology PUnit.{1} X ∅ M q) : Prop :=
  ∃ (j : J) (f : hW.Cochain M j₀ q), hW.germ f = x ∧
    IsLimitClass hW.toIsCofinalFamily hW.isNerveOf_nerve j (f ∘ₗ hW.res (h₀ j) q) c

variable {M h₀} {hW}

theorem IsGermClass.exists_ge {q : ℕ} {x : hW.Germ M h₀ q} {c : cohomology PUnit.{1} X ∅ M q}
    (hx : IsGermClass hW M h₀ x c) (k : J) : ∃ (j : J) (_ : k ≤ j) (f : hW.Cochain M j₀ q),
      hW.germ f = x ∧ ∀ l, j ≤ l →
        IsLimitClass hW.toIsCofinalFamily hW.isNerveOf_nerve l (f ∘ₗ hW.res (h₀ l) q) c := by
  obtain ⟨j, f, hf, hc⟩ := hx
  obtain ⟨l, hjl, hkl⟩ := exists_ge_ge j k
  refine ⟨l, hkl, f, hf, fun i hi => ?_⟩
  have h := hc.restrict notMem_bot (hjl.trans hi)
  rw [LinearMap.comp_assoc] at h
  exact (hW.res_comp (h₀ j) (hjl.trans hi) q) ▸ h

theorem IsGermClass.add {q : ℕ} {x y : hW.Germ M h₀ q} {c d : cohomology PUnit.{1} X ∅ M q}
    (hx : IsGermClass hW M h₀ x c) (hy : IsGermClass hW M h₀ y d) :
    IsGermClass hW M h₀ (x + y) (c + d) := by
  obtain ⟨j, -, f, rfl, hf⟩ := hx.exists_ge j₀
  obtain ⟨k, hjk, g, rfl, hg⟩ := hy.exists_ge j
  refine ⟨k, f + g, rfl, ?_⟩
  rw [LinearMap.add_comp]
  exact (hf k hjk).add (hg k le_rfl)

theorem IsGermClass.sub {q : ℕ} {x y : hW.Germ M h₀ q} {c d : cohomology PUnit.{1} X ∅ M q}
    (hx : IsGermClass hW M h₀ x c) (hy : IsGermClass hW M h₀ y d) :
    IsGermClass hW M h₀ (x - y) (c - d) := by
  obtain ⟨j, -, f, rfl, hf⟩ := hx.exists_ge j₀
  obtain ⟨k, hjk, g, rfl, hg⟩ := hy.exists_ge j
  refine ⟨k, f - g, rfl, ?_⟩
  rw [LinearMap.sub_comp]
  exact (hf k hjk).sub (hg k le_rfl)

/-- **A germ represents `0` if and only if it is a coboundary.** -/
theorem IsGermClass.eq_zero_iff {q : ℕ} {x : hW.Germ M h₀ (q + 1)}
    {c : cohomology PUnit.{1} X ∅ M (q + 1)} (hx : IsGermClass hW M h₀ x c) :
    c = 0 ↔ ∃ y, hW.germD M h₀ q y = x := by
  constructor
  · intro hc
    obtain ⟨j, f, rfl, hf⟩ := hx
    obtain ⟨j', hj', g, hg⟩ := (hf.eq_zero_iff notMem_bot).1 hc
    refine ⟨hW.germ (g ∘ₗ hW.ret j₀ j' q), (hW.germD_germ_eq_iff M h₀).2 ⟨j', ?_⟩⟩
    rw [LinearMap.comp_assoc, hW.boundary_comp_res, ← LinearMap.comp_assoc, comp_ret_comp_res, hg,
      LinearMap.comp_assoc]
    exact congrArg (f ∘ₗ ·) (hW.res_comp _ _ _)
  · rintro ⟨y, rfl⟩
    obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨j, -, f, hf, hc⟩ := hx.exists_ge j₀
    obtain ⟨k, hk⟩ := (hW.germD_germ_eq_iff M h₀).1 hf.symm
    obtain ⟨l, hjl, hkl⟩ := exists_ge_ge j k
    refine ((hc l hjl).eq_zero_iff notMem_bot).2 ⟨l, le_rfl, g ∘ₗ hW.res (h₀ l) q, ?_⟩
    have h1 : f ∘ₗ hW.res (h₀ l) (q + 1) =
        (g ∘ₗ RelChain.boundary ℤ q) ∘ₗ hW.res (h₀ l) (q + 1) := by
      rw [← hW.res_comp (h₀ k) hkl, ← LinearMap.comp_assoc, ← hk, LinearMap.comp_assoc]
    change _ = (f ∘ₗ hW.res (h₀ l) (q + 1)) ∘ₗ hW.res (le_refl l) (q + 1)
    rw [LinearMap.comp_assoc _ _ f, hW.res_comp, h1, LinearMap.comp_assoc, LinearMap.comp_assoc,
      hW.boundary_comp_res]

/-- A germ represents at most one class. -/
theorem IsGermClass.unique {q : ℕ} {x : hW.Germ M h₀ (q + 1)}
    {c d : cohomology PUnit.{1} X ∅ M (q + 1)} (hc : IsGermClass hW M h₀ x c)
    (hd : IsGermClass hW M h₀ x d) : c = d := by
  have h := hc.sub hd
  rw [sub_self] at h
  exact sub_eq_zero.1 (h.eq_zero_iff.2 ⟨0, map_zero _⟩)

variable (M h₀) (hW)

/-- The germ of a cocycle represents a class. -/
theorem exists_isGermClass {q : ℕ} (x : hW.Germ M h₀ q) (hx : hW.germD M h₀ q x = 0) :
    ∃ c, IsGermClass hW M h₀ x c := by
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨j, hj⟩ := (hW.germD_germ_eq_zero_iff M h₀).1 hx
  obtain ⟨c, hc⟩ := exists_isLimitClass hW.toIsCofinalFamily hW.isNerveOf_nerve _ hj
  exact ⟨c, j, f, rfl, hc⟩

/-- Every class is represented by the germ of a cocycle. -/
theorem exists_isGermClass_eq {q : ℕ} (c : cohomology PUnit.{1} X ∅ M q) :
    ∃ x, hW.germD M h₀ q x = 0 ∧ IsGermClass hW M h₀ x c := by
  have : Nonempty J := ⟨j₀⟩
  obtain ⟨j, f, hf, hc⟩ :=
    exists_isLimitClass_eq hW.toIsCofinalFamily hW.isNerveOf_nerve notMem_bot c
  refine ⟨hW.germ (f ∘ₗ hW.ret j₀ j q), (hW.germD_germ_eq_zero_iff M h₀).2 ⟨j, ?_⟩, j, _, rfl, ?_⟩
  · rw [comp_ret_comp_res, hf]
  · rwa [comp_ret_comp_res]

/-- **Exactness of the complex of germs** in degree `q + 1` if `Ȟᵠ⁺¹(X; M) = 0`. -/
theorem exists_germD_eq {q : ℕ} [Subsingleton (cohomology PUnit.{1} X ∅ M (q + 1))]
    (x : hW.Germ M h₀ (q + 1)) (hx : hW.germD M h₀ (q + 1) x = 0) :
    ∃ y, hW.germD M h₀ q y = x :=
  let ⟨c, hc⟩ := hW.exists_isGermClass M h₀ x hx
  hc.eq_zero_iff.1 (Subsingleton.elim c 0)

section Action

variable [LinearOrder (orbitRel.Quotient G X)] [IsOrbitOrder G X]

/-- **The action of `G` on germs.** -/
def germRep (q : ℕ) : Representation ℤ G (hW.Germ M h₀ q) where
  toFun g := hW.germMap M h₀ (fun _ => chainRep ℤ q g⁻¹) fun j =>
    hW.chainRep_comp_res g⁻¹ (h₀ j) q
  map_one' := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [germMap_germ, inv_one, map_one]
    rfl
  map_mul' g h := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have h1 : f ∘ₗ chainRep ℤ q (g * h)⁻¹ = (f ∘ₗ chainRep ℤ q h⁻¹) ∘ₗ chainRep ℤ q g⁻¹ := by
      rw [mul_inv_rev, map_mul, Module.End.mul_eq_comp, LinearMap.comp_assoc]
    rw [germMap_germ, h1, mul_apply_eq_comp, germMap_germ, germMap_germ]

theorem germRep_germ {q : ℕ} (g : G) (f : hW.Cochain M j₀ q) :
    hW.germRep M h₀ q g (hW.germ f) = hW.germ (f ∘ₗ chainRep ℤ q g⁻¹) :=
  rfl

theorem germD_germRep {q : ℕ} (g : G) (x : hW.Germ M h₀ q) :
    hW.germD M h₀ q (hW.germRep M h₀ q g x) = hW.germRep M h₀ (q + 1) g (hW.germD M h₀ q x) := by
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [germRep_germ, germD_germ, germD_germ, germRep_germ, LinearMap.comp_assoc,
    LinearMap.comp_assoc, boundary_comp_chainRep]

/-- The sum over `G` of the conjugates of the restriction to the first part is the identity. -/
theorem sum_germRep_germMap_firstPart [Fintype G]
    (hfree : ∀ (g : G) (x : X), g • x = x → g = 1) (q : ℕ) (x : hW.Germ M h₀ q) :
    ∑ g : G, hW.germRep M h₀ q g⁻¹ (hW.germMap M h₀ (fun j => hW.firstPart j q)
      (fun j => hW.firstPart_comp_res (h₀ j) q) (hW.germRep M h₀ q g x)) = x := by
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have h (g : G) : hW.germRep M h₀ q g⁻¹ (hW.germMap M h₀ (fun j => hW.firstPart j q)
      (fun j => hW.firstPart_comp_res (h₀ j) q) (hW.germRep M h₀ q g (hW.germ f))) =
      (hW.nullCochain M h₀ q).mkQ
        (f ∘ₗ chainRep ℤ q g⁻¹ ∘ₗ hW.firstPart j₀ q ∘ₗ chainRep ℤ q g) := by
    rw [germRep_germ, germMap_germ, germRep_germ, inv_inv, LinearMap.comp_assoc,
      LinearMap.comp_assoc]
    exact (Submodule.mkQ_apply _ _).symm
  refine (Finset.sum_congr rfl fun g _ => h g).trans ((map_sum _ _ _).symm.trans ?_)
  refine congrArg (hW.nullCochain M h₀ q).mkQ (LinearMap.ext fun c => ?_)
  rw [LinearMap.sum_apply]
  exact (map_sum f _ _).symm.trans (congrArg f (hW.sum_chainRep_firstPart hfree j₀ q c))

/-- **The modules of germs have no cohomology in positive degrees**, for a free action. -/
theorem isZero_groupCohomology_germRep [Fintype G]
    (hfree : ∀ (g : G) (x : X), g • x = x → g = 1) (q i : ℕ) :
    IsZero (groupCohomology (Rep.of (hW.germRep M h₀ q)) (i + 1)) := by
  refine GroupCohomology.isZero_groupCohomology_succ_of_sum _
    (hW.germMap M h₀ (fun j => hW.firstPart j q) fun j => hW.firstPart_comp_res (h₀ j) q)
    (hW.sum_germRep_germMap_firstPart M h₀ hfree q) i

/-- **Exactness of the complex of invariants** in degree `q + 1` if `Ȟᵠ⁺¹(X/G; M) = 0`. -/
theorem exists_germD_eq_of_mem_invariants [Finite G] [ContinuousConstSMul G X] {q : ℕ}
    [Subsingleton (cohomology PUnit.{1} (orbitRel.Quotient G X) ∅ M (q + 1))]
    (x : hW.Germ M h₀ (q + 1)) (hxG : x ∈ (hW.germRep M h₀ (q + 1)).invariants)
    (hx : hW.germD M h₀ (q + 1) x = 0) :
    ∃ y ∈ (hW.germRep M h₀ q).invariants, hW.germD M h₀ q y = x := by
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨j, hj⟩ := (hW.germD_germ_eq_zero_iff M h₀).1 hx
  -- a covering on which the cochain is an invariant cocycle
  have h (g : G) : ∃ k, (f ∘ₗ chainRep ℤ (q + 1) g) ∘ₗ hW.res (h₀ k) (q + 1) =
      f ∘ₗ hW.res (h₀ k) (q + 1) := by
    have h1 := hxG g⁻¹
    rw [germRep_germ, inv_inv] at h1
    exact (hW.germ_eq_iff M h₀).1 h1
  choose k hk using h
  have : Nonempty J := ⟨j₀⟩
  obtain ⟨l₀, hl₀⟩ := Finite.exists_le k
  obtain ⟨l, hl₀l, hjl⟩ := exists_ge_ge l₀ j
  have hl (g : G) : k g ≤ l := (hl₀ g).trans hl₀l
  have hinv (g : G) : (f ∘ₗ hW.res (h₀ l) (q + 1)) ∘ₗ chainRep ℤ (q + 1) g =
      f ∘ₗ hW.res (h₀ l) (q + 1) := by
    rw [LinearMap.comp_assoc, ← hW.chainRep_comp_res, ← hW.res_comp (h₀ (k g)) (hl g),
      ← LinearMap.comp_assoc, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc, hk g]
  have hcoc : (f ∘ₗ hW.res (h₀ l) (q + 1)) ∘ₗ RelChain.boundary ℤ (q + 1) = 0 := by
    rw [LinearMap.comp_assoc, ← hW.boundary_comp_res, ← hW.res_comp (h₀ j) hjl,
      ← LinearMap.comp_assoc (hW.res hjl _), hW.boundary_comp_res, LinearMap.comp_assoc,
      ← LinearMap.comp_assoc, ← LinearMap.comp_assoc, hj, LinearMap.zero_comp]
  -- the cocycle of the orbit complex
  obtain ⟨f', hf'⟩ := hW.exists_descend _ hinv
  have hcoc' : f' ∘ₗ RelChain.boundary ℤ (q + 1) = 0 := by
    refine LinearMap.ext fun z => ?_
    obtain ⟨w, rfl⟩ := hW.surjective_quotientChainMap (q + 2) z
    have h1 := RelChain.boundary_comp_map (R := ℤ) ((hW.nerve l).quotientProjSimplicialMap G)
      (quotientProjSimplicialMap_mapsTo (L := ⊥)) (q + 1)
    have h2 := LinearMap.congr_fun hcoc w
    rw [← hf', LinearMap.comp_assoc] at h2
    exact (congrArg f' (LinearMap.congr_fun h1 w)).trans h2
  obtain ⟨c, hc⟩ := exists_isLimitClass hW.isCofinalFamily_orbitFamily hW.isNerveOf_quotient _ hcoc'
  obtain ⟨l', hl', g', hg'⟩ := (hc.eq_zero_iff notMem_preQuotient_bot).1 (Subsingleton.elim c 0)
  -- the invariant cochain of the smaller covering
  set u : hW.Cochain M l' q := g' ∘ₗ quotientChainMap (G := G) ℤ q with hu
  have huG (g : G) : u ∘ₗ chainRep ℤ q g = u := by
    rw [hu, LinearMap.comp_assoc, quotientChainMap_comp_chainRep]
  have hub : u ∘ₗ RelChain.boundary ℤ q = f ∘ₗ hW.res (h₀ l') (q + 1) := by
    have h1 := RelChain.boundary_comp_map (R := ℤ) ((hW.nerve l').quotientProjSimplicialMap G)
      (quotientProjSimplicialMap_mapsTo (L := ⊥)) q
    calc u ∘ₗ RelChain.boundary ℤ q
        = (g' ∘ₗ RelChain.boundary ℤ q) ∘ₗ quotientChainMap (G := G) ℤ (q + 1) := by
          rw [hu, LinearMap.comp_assoc, LinearMap.comp_assoc]
          exact congrArg (g' ∘ₗ ·) h1.symm
      _ = (f' ∘ₗ quotientChainMap (G := G) ℤ (q + 1)) ∘ₗ hW.res hl' (q + 1) := by
          rw [hg', LinearMap.comp_assoc, LinearMap.comp_assoc, hW.quotientChainMap_comp_res]
      _ = f ∘ₗ hW.res (h₀ l') (q + 1) := by
          rw [hf', LinearMap.comp_assoc, hW.res_comp]
  refine ⟨hW.germ (u ∘ₗ hW.ret j₀ l' q), fun g => ?_, (hW.germD_germ_eq_iff M h₀).2 ⟨l', ?_⟩⟩
  · rw [germRep_germ, LinearMap.comp_assoc, hW.ret_comp_chainRep, ← LinearMap.comp_assoc, huG]
  · rw [LinearMap.comp_assoc, hW.boundary_comp_res, ← LinearMap.comp_assoc, comp_ret_comp_res, hub]

end Action

end TopComb.Cech.IsEquivariantFamily
