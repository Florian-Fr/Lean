module

public import TopComb.Index.InvolutionDegree.Chains
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance

/-!
# Homology classes modulo two and their cycles

The singular homology `H X n` of a space with coefficients in `ℤ/2`, and the relation `IsCls x a`
between a singular cycle `x` and its homology class `a`. Every class has a cycle, every cycle has
exactly one class, the class is zero exactly for boundaries, and continuous maps preserve the
relation.
-/

@[expose] public section

open CategoryTheory Limits Set TauCeti

namespace TopComb.InvolutionDegree

noncomputable section

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Singular cycles; in degree `0` every chain is a cycle. -/
def IsCyc : ∀ n, Chain X n → Prop
  | 0, _ => True
  | n + 1, x => bd X n x = 0

theorem smith_isCycle_iff {t : C(X, X)} (ht : ∀ x, t (t x) = x) {n : ℕ} {x : Chain X n} :
    (smith t ht).IsCycle n x ↔ IsCyc n x := by
  cases n <;> rfl

/-- Singular homology with coefficients in `ℤ/2`. -/
abbrev H (X : Type) [TopologicalSpace X] (n : ℕ) : ModuleCat.{0} (ZMod 2) :=
  ((singularChains (ZMod 2)).obj (TopCat.of X)).homology n

/-- The map of homology induced by a continuous map. -/
abbrev hmap (f : C(X, Y)) (n : ℕ) : H X n →ₗ[ZMod 2] H Y n :=
  (HomologicalComplex.homologyMap ((singularChains (ZMod 2)).map (TopCat.ofHom f)) n).hom

theorem push_incl_injective (A : Set X) (n : ℕ) : Function.Injective (push (incl A) n) := by
  have hinj : Function.Injective (Simp.push (n := n) (incl A)) := by
    intro σ σ' h1
    apply ((TopCat.of A).toSSetObjEquiv _).injective
    have h2 := congrArg Simp.map h1
    rw [Simp.map_push, Simp.map_push] at h2
    exact ContinuousMap.ext fun x => Subtype.ext (DFunLike.congr_fun h2 x)
  intro c c' h
  apply (coeff A n).injective
  apply Finsupp.mapDomain_injective hinj
  rw [← coeff_push, ← coeff_push, h]

theorem isCyc_of_push_incl {A : Set X} {n : ℕ} {c : Chain A n} (h : IsCyc n (push (incl A) n c)) :
    IsCyc n c := by
  cases n with
  | zero => trivial
  | succ n =>
    refine push_incl_injective A n ?_
    rw [← bd_push, map_zero]
    exact h

/-- `a` is the class of the cycle `x`. -/
def IsCls {n : ℕ} (x : Chain X n) (a : H X n) : Prop :=
  ∃ c : ((singularChains (ZMod 2)).obj (TopCat.of X)).cycles n,
    (((singularChains (ZMod 2)).obj (TopCat.of X)).iCycles n).hom c = x ∧
      (((singularChains (ZMod 2)).obj (TopCat.of X)).homologyπ n).hom c = a

variable {n : ℕ} {x y : Chain X n} {a b : H X n}

theorem exists_isCls (a : H X n) : ∃ x : Chain X n, IsCls x a := by
  obtain ⟨c, hc⟩ := (ModuleCat.epi_iff_surjective
    (((singularChains (ZMod 2)).obj (TopCat.of X)).homologyπ n)).1 inferInstance a
  exact ⟨_, c, rfl, hc⟩

theorem IsCls.isCyc (h : IsCls x a) : IsCyc n x := by
  obtain ⟨c, rfl, -⟩ := h
  cases n with
  | zero => trivial
  | succ n =>
    exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (((singularChains (ZMod 2)).obj (TopCat.of X)).iCycles_d (n + 1) n)) c :)

theorem IsCyc.exists_isCls (h : IsCyc n x) : ∃ a, IsCls x a := by
  let K := (singularChains (ZMod 2)).obj (TopCat.of X)
  let k : ModuleCat.of (ZMod 2) (ZMod 2) ⟶ K.X n :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton _ _ x)
  have hk : k ≫ K.d n ((ComplexShape.down ℕ).next n) = 0 := by
    cases n with
    | zero => rw [K.shape _ _ (by simp), comp_zero]
    | succ n =>
      rw [ChainComplex.next_nat_succ]
      refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
      change K.d (n + 1) n ((1 : ZMod 2) • x) = 0
      rw [one_smul]
      exact h
  refine ⟨_, K.liftCycles k _ rfl hk 1, ?_, rfl⟩
  refine
    (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (K.liftCycles_i k _ rfl hk)) 1 : _).trans ?_
  exact one_smul _ x

theorem IsCls.unique (h : IsCls x a) (h' : IsCls x b) : a = b := by
  obtain ⟨c, h1, rfl⟩ := h
  obtain ⟨c', h2, rfl⟩ := h'
  have : c = c' := (ModuleCat.mono_iff_injective
    (((singularChains (ZMod 2)).obj (TopCat.of X)).iCycles n)).1 inferInstance (h1.trans h2.symm)
  rw [this]

theorem IsCls.add (h : IsCls x a) (h' : IsCls y b) : IsCls (x + y) (a + b) := by
  obtain ⟨c, rfl, rfl⟩ := h
  obtain ⟨c', rfl, rfl⟩ := h'
  exact ⟨c + c', map_add _ _ _, map_add _ _ _⟩

theorem isCls_zero : IsCls (0 : Chain X n) 0 := ⟨0, map_zero _, map_zero _⟩

theorem IsCls.map (f : C(X, Y)) (h : IsCls x a) : IsCls (push f n x) (hmap f n a) := by
  obtain ⟨c, rfl, rfl⟩ := h
  let φ := (singularChains (ZMod 2)).map (TopCat.ofHom f)
  refine ⟨(HomologicalComplex.cyclesMap φ n).hom c, ?_, ?_⟩
  · exact (LinearMap.congr_fun
      (congrArg ModuleCat.Hom.hom (HomologicalComplex.cyclesMap_i φ n)) c :)
  · exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (HomologicalComplex.homologyπ_naturality φ n)) c).symm

theorem isCls_bd (z : Chain X (n + 1)) : IsCls (bd X n z) 0 := by
  let K := (singularChains (ZMod 2)).obj (TopCat.of X)
  refine ⟨K.toCycles (n + 1) n z, ?_, ?_⟩
  · exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (K.toCycles_i (n + 1) n)) z :)
  · exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (K.toCycles_comp_homologyπ (n + 1) n)) z :)

/-- The class of a cycle is zero exactly if the cycle is a boundary. -/
theorem IsCls.eq_zero_iff (h : IsCls x a) : a = 0 ↔ ∃ z, x = bd X n z := by
  let K := (singularChains (ZMod 2)).obj (TopCat.of X)
  constructor
  · rintro rfl
    obtain ⟨c, rfl, hc⟩ := h
    let S : ShortComplex (ModuleCat.{0} (ZMod 2)) :=
      .mk (K.toCycles (n + 1) n) (K.homologyπ n) (K.toCycles_comp_homologyπ (n + 1) n)
    have hS : S.Exact := S.exact_of_g_is_cokernel
      (K.homologyIsCokernel (n + 1) n (ChainComplex.prev _ _))
    obtain ⟨z, hz⟩ := (ShortComplex.moduleCat_exact_iff S).1 hS c hc
    refine ⟨z, ?_⟩
    rw [← hz]
    exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (K.toCycles_i (n + 1) n)) z :)
  · rintro ⟨z, rfl⟩
    exact h.unique (isCls_bd z)

/-- If the homology vanishes in degree `n`, then every cycle of degree `n` is a boundary. -/
theorem exists_eq_bd (h : IsZero (H X n)) (hx : IsCyc n x) : ∃ z, x = bd X n z := by
  obtain ⟨a, ha⟩ := hx.exists_isCls
  have := ModuleCat.subsingleton_of_isZero h
  exact ha.eq_zero_iff.1 (Subsingleton.elim _ _)

theorem hmap_id (a : H X n) : hmap (.id X) n a = a := by
  obtain ⟨x, hx⟩ := exists_isCls a
  have h := hx.map (.id X)
  rw [push_id] at h
  exact h.unique hx

theorem hmap_hmap (g : C(Y, Z)) (f : C(X, Y)) (a : H X n) :
    hmap g n (hmap f n a) = hmap (g.comp f) n a := by
  obtain ⟨x, hx⟩ := exists_isCls a
  have h := (hx.map f).map g
  rw [push_push] at h
  exact h.unique (hx.map _)

/-- Homotopic maps induce the same map of homology. -/
theorem hmap_congr {f g : C(X, Y)} (h : f.Homotopic g) : hmap f n = hmap g n := by
  obtain ⟨F⟩ := h
  let F' : TopCat.Homotopy (TopCat.ofHom f) (TopCat.ofHom g) := F
  exact congrArg ModuleCat.Hom.hom
    (F'.congr_homologyMap_singularChainComplexFunctor (ModuleCat.of (ZMod 2) (ZMod 2)) n)

end

end TopComb.InvolutionDegree
