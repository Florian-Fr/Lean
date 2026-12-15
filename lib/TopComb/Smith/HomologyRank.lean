module

public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.SetTheory.Cardinal.ENat
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Homology.EulerCharacteristic

@[expose] public section

/-!
# Products, ranks and Euler characteristics of chain complexes of modules

Homological algebra used for the Smith sequences and Floyd's theorems (Bredon, *Introduction to
Compact Transformation Groups*, Sections III.3–III.4):

* `TopComb.prodChainComplex A B`: the direct sum of two chain complexes of modules, degreewise the
  product, and `TopComb.homologyProdEquiv`: its homology is the product of the homologies.
* `TopComb.rankENat R M`: the rank of a module in `ℕ∞` (infinite ranks become `⊤`), and
  `TopComb.rankENat_le_of_exact`: in an exact sequence `A → B → C`, `rk B ≤ rk A + rk C`.
* `TopComb.homologyEulerChar X`: `∑ (−1)^j dim H_j(X)` (a `finsum`), equal to Mathlib's
  `HomologicalComplex.homologyEulerChar` (`TopComb.homologyEulerChar_eq_homologicalComplex`), and
  `TopComb.homologyEulerChar_shortExact`: the Euler characteristic is additive on short exact
  sequences of chain complexes whose homology is finite-dimensional and bounded (Bredon, p. 128:
  the Euler characteristic of an exact triangle).
-/

noncomputable section

open CategoryTheory Limits

namespace TopComb

universe v w

section Product

variable {R : Type v} [Ring R]

/-- The direct sum of two chain complexes of modules, `(A ⊕ B)_n = A_n × B_n`. -/
def prodChainComplex (A B : ChainComplex (ModuleCat.{w} R) ℕ) : ChainComplex (ModuleCat.{w} R) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of R (A.X n × B.X n))
    (fun n => ModuleCat.ofHom ((A.d (n + 1) n).hom.prodMap (B.d (n + 1) n).hom)) fun n => by
      apply ModuleCat.hom_ext
      rw [ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom, LinearMap.prodMap_comp,
        ← ModuleCat.hom_comp, ← ModuleCat.hom_comp, A.d_comp_d, B.d_comp_d]
      rfl

variable (A B : ChainComplex (ModuleCat.{w} R) ℕ)

@[simp]
theorem prodChainComplex_X (n : ℕ) :
    (prodChainComplex A B).X n = ModuleCat.of R (A.X n × B.X n) :=
  rfl

@[simp]
theorem prodChainComplex_d (n : ℕ) :
    (prodChainComplex A B).d (n + 1) n =
      ModuleCat.ofHom ((A.d (n + 1) n).hom.prodMap (B.d (n + 1) n).hom) := by
  simp [prodChainComplex]

namespace prodChainComplex

/-- The inclusion of the first summand. -/
def inl : A ⟶ prodChainComplex A B :=
  ChainComplex.ofHom (fun n => ModuleCat.ofHom (LinearMap.inl R (A.X n) (B.X n))) fun n => by
    rw [prodChainComplex_d]; apply ModuleCat.hom_ext; refine LinearMap.ext fun a => ?_
    exact Prod.ext rfl (map_zero (B.d (n + 1) n).hom)

/-- The inclusion of the second summand. -/
def inr : B ⟶ prodChainComplex A B :=
  ChainComplex.ofHom (fun n => ModuleCat.ofHom (LinearMap.inr R (A.X n) (B.X n))) fun n => by
    rw [prodChainComplex_d]; apply ModuleCat.hom_ext; refine LinearMap.ext fun b => ?_
    exact Prod.ext (map_zero (A.d (n + 1) n).hom) rfl

/-- The projection to the first summand. -/
def fst : prodChainComplex A B ⟶ A :=
  ChainComplex.ofHom (fun n => ModuleCat.ofHom (LinearMap.fst R (A.X n) (B.X n))) fun n => by
    rw [prodChainComplex_d]; apply ModuleCat.hom_ext; exact LinearMap.ext fun _ => rfl

/-- The projection to the second summand. -/
def snd : prodChainComplex A B ⟶ B :=
  ChainComplex.ofHom (fun n => ModuleCat.ofHom (LinearMap.snd R (A.X n) (B.X n))) fun n => by
    rw [prodChainComplex_d]; apply ModuleCat.hom_ext; exact LinearMap.ext fun _ => rfl

@[simp] theorem inl_f (n : ℕ) :
    (inl A B).f n = ModuleCat.ofHom (LinearMap.inl R (A.X n) (B.X n)) := rfl
@[simp] theorem inr_f (n : ℕ) :
    (inr A B).f n = ModuleCat.ofHom (LinearMap.inr R (A.X n) (B.X n)) := rfl
@[simp] theorem fst_f (n : ℕ) :
    (fst A B).f n = ModuleCat.ofHom (LinearMap.fst R (A.X n) (B.X n)) := rfl
@[simp] theorem snd_f (n : ℕ) :
    (snd A B).f n = ModuleCat.ofHom (LinearMap.snd R (A.X n) (B.X n)) := rfl

@[simp] theorem inl_fst : inl A B ≫ fst A B = 𝟙 A := by
  ext n : 1; apply ModuleCat.hom_ext; exact LinearMap.ext fun _ => rfl
@[simp] theorem inr_snd : inr A B ≫ snd A B = 𝟙 B := by
  ext n : 1; apply ModuleCat.hom_ext; exact LinearMap.ext fun _ => rfl
@[simp] theorem inl_snd : inl A B ≫ snd A B = 0 := by
  ext n : 1; apply ModuleCat.hom_ext; exact LinearMap.ext fun _ => rfl
@[simp] theorem inr_fst : inr A B ≫ fst A B = 0 := by
  ext n : 1; apply ModuleCat.hom_ext; exact LinearMap.ext fun _ => rfl
theorem total : fst A B ≫ inl A B + snd A B ≫ inr A B = 𝟙 _ := by
  ext n : 1; apply ModuleCat.hom_ext
  exact LinearMap.ext fun _ => Prod.ext (add_zero _) (zero_add _)

end prodChainComplex

open HomologicalComplex prodChainComplex in
/-- **The homology of a direct sum** is the product of the homologies. -/
def homologyProdEquiv (n : ℕ) :
    (prodChainComplex A B).homology n ≃ₗ[R] A.homology n × B.homology n := by
  have e : ∀ {X Y Z : ChainComplex (ModuleCat.{w} R) ℕ} (φ : X ⟶ Y) (ψ : Y ⟶ Z) (x),
      (homologyMap ψ n).hom ((homologyMap φ n).hom x) = (homologyMap (φ ≫ ψ) n).hom x :=
    fun φ ψ x => by rw [homologyMap_comp]; rfl
  refine LinearEquiv.ofLinearMap ((homologyMap (fst A B) n).hom.prod (homologyMap (snd A B) n).hom)
    ((homologyMap (inl A B) n).hom.coprod (homologyMap (inr A B) n).hom) ?_ ?_
  · refine LinearMap.ext fun ⟨a, b⟩ => Prod.ext ?_ ?_
    · change (homologyMap (fst A B) n).hom
        ((homologyMap (inl A B) n).hom a + (homologyMap (inr A B) n).hom b) = a
      rw [map_add, e, e, inl_fst, inr_fst, homologyMap_id, homologyMap_zero]
      simp
    · change (homologyMap (snd A B) n).hom
        ((homologyMap (inl A B) n).hom a + (homologyMap (inr A B) n).hom b) = b
      rw [map_add, e, e, inl_snd, inr_snd, homologyMap_id, homologyMap_zero]
      simp
  · refine LinearMap.ext fun x => ?_
    change (homologyMap (inl A B) n).hom ((homologyMap (fst A B) n).hom x) +
      (homologyMap (inr A B) n).hom ((homologyMap (snd A B) n).hom x) = x
    rw [e, e, ← LinearMap.add_apply, ← ModuleCat.hom_add, ← homologyMap_add, total,
      homologyMap_id]
    rfl

open HomologicalComplex prodChainComplex in
theorem homologyProdEquiv_symm_apply (n : ℕ) (x : A.homology n × B.homology n) :
    (homologyProdEquiv A B n).symm x =
      (homologyMap (inl A B) n).hom x.1 + (homologyMap (inr A B) n).hom x.2 :=
  rfl

end Product

section Rank

/-- The rank of a module, in `ℕ∞`: infinite ranks become `⊤`. -/
abbrev rankENat (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M] : ℕ∞ :=
  Cardinal.toENat (Module.rank R M)

variable {k : Type v} [DivisionRing k]

/-- **Ranks in an exact sequence**: if `A → B → C` is exact, `rk B ≤ rk A + rk C`. -/
theorem rankENat_le_of_exact {A B C : Type w} [AddCommGroup A] [Module k A] [AddCommGroup B]
    [Module k B] [AddCommGroup C] [Module k C] {f : A →ₗ[k] B} {g : B →ₗ[k] C}
    (h : Function.Exact f g) : rankENat k B ≤ rankENat k A + rankENat k C := by
  have hker : LinearMap.ker g = LinearMap.range f := h.linearMap_ker_eq
  have h1 := LinearMap.rank_range_add_rank_ker g
  rw [hker] at h1
  have h2 : Module.rank k B ≤ Module.rank k A + Module.rank k C := by
    rw [← h1, add_comm]
    exact add_le_add (rank_range_le f) (Submodule.rank_le _)
  calc rankENat k B ≤ Cardinal.toENat (Module.rank k A + Module.rank k C) :=
        OrderHomClass.mono Cardinal.toENat h2
    _ = rankENat k A + rankENat k C := map_add Cardinal.toENat _ _

/-- The rank of a product. -/
theorem rankENat_prod {A B : Type w} [AddCommGroup A] [Module k A] [AddCommGroup B]
    [Module k B] : rankENat k (A × B) = rankENat k A + rankENat k B := by
  simp [rankENat, map_add]

/-- Linearly equivalent modules have the same rank. -/
theorem rankENat_congr {A B : Type w} [AddCommGroup A] [Module k A] [AddCommGroup B]
    [Module k B] (e : A ≃ₗ[k] B) : rankENat k A = rankENat k B := by
  rw [rankENat, rankENat, e.rank_eq]

/-- A subsingleton module has rank `0`. -/
theorem rankENat_eq_zero {A : Type w} [AddCommGroup A] [Module k A] [Subsingleton A] :
    rankENat k A = 0 := by
  simp [rankENat, rank_subsingleton']

/-- The homology of a complex vanishes in a degree where the complex vanishes. -/
theorem subsingleton_homology_of_subsingleton {R : Type v} [Ring R]
    (X : ChainComplex (ModuleCat.{w} R) ℕ) (n : ℕ) (h : Subsingleton (X.X n)) :
    Subsingleton (X.homology n) :=
  ModuleCat.subsingleton_of_isZero (ShortComplex.isZero_homology_of_isZero_X₂ (X.sc n)
    (@ModuleCat.isZero_of_subsingleton _ _ (X.X n) h))

/-- A module of finite rank is finite-dimensional. -/
theorem finiteDimensional_of_rankENat_lt_top {k : Type v} [Field k] {M : Type w}
    [AddCommGroup M] [Module k M] (h : rankENat k M < ⊤) : FiniteDimensional k M :=
  Module.rank_lt_aleph0_iff.mp (Cardinal.toENat_lt_top.mp h)

/-- For a finite-dimensional module, the rank in `ℕ∞` is the `finrank`. -/
theorem rankENat_eq_finrank {k : Type v} [Field k] {M : Type w} [AddCommGroup M] [Module k M]
    [FiniteDimensional k M] : rankENat k M = Module.finrank k M := by
  rw [rankENat, ← Module.finrank_eq_rank]; simp

end Rank

section Euler

variable {k : Type v} [Field k]

/-- The Euler characteristic `∑ (−1)^j dim H_j(X)` of the homology of a chain complex of vector
spaces (a `finsum`; meaningful when the homology is finite-dimensional and bounded). -/
def homologyEulerChar (X : ChainComplex (ModuleCat.{w} k) ℕ) : ℤ :=
  ∑ᶠ j : ℕ, (-1) ^ j * (Module.finrank k (X.homology j) : ℤ)

/-- `homologyEulerChar` is Mathlib's homological Euler characteristic
`HomologicalComplex.homologyEulerChar` for chain complexes indexed by `ℕ`. -/
theorem homologyEulerChar_eq_homologicalComplex (X : ChainComplex (ModuleCat.{w} k) ℕ) :
    homologyEulerChar X = HomologicalComplex.homologyEulerChar X := by
  simp [homologyEulerChar, HomologicalComplex.homologyEulerChar, GradedObject.eulerChar]

/-- The Euler characteristic as a finite sum, when the homology vanishes in degrees `≥ N`. -/
theorem homologyEulerChar_eq_sum (X : ChainComplex (ModuleCat.{w} k) ℕ) (N : ℕ)
    (hN : ∀ j, N ≤ j → Subsingleton (X.homology j)) :
    homologyEulerChar X =
      ∑ j ∈ Finset.range N, (-1) ^ j * (Module.finrank k (X.homology j) : ℤ) := by
  refine finsum_eq_sum_of_support_subset _ fun j hj => ?_
  rw [Finset.coe_range, Set.mem_Iio]
  by_contra h
  have := hN j (not_lt.mp h)
  exact hj (by simp only [Module.finrank_zero_of_subsingleton]; simp)

/-- Telescoping of `∑ (−1)^j (x_{j+1} + x_j)`. -/
private theorem sum_alternating_telescope (x : ℕ → ℤ) (N : ℕ) :
    ∑ j ∈ Finset.range N, (-1) ^ j * (x (j + 1) + x j) = x 0 - (-1) ^ N * x N := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

open HomologicalComplex in
/-- **The Euler characteristic is additive on short exact sequences** of chain complexes of
vector spaces with finite-dimensional homology vanishing in large degrees (Bredon, p. 128). -/
theorem homologyEulerChar_shortExact {S : ShortComplex (ChainComplex (ModuleCat.{w} k) ℕ)}
    (hS : S.ShortExact) (N : ℕ)
    (hfin₁ : ∀ j, FiniteDimensional k (S.X₁.homology j))
    (hfin₂ : ∀ j, FiniteDimensional k (S.X₂.homology j))
    (hfin₃ : ∀ j, FiniteDimensional k (S.X₃.homology j))
    (hN₁ : ∀ j, N ≤ j → Subsingleton (S.X₁.homology j))
    (hN₂ : ∀ j, N ≤ j → Subsingleton (S.X₂.homology j))
    (hN₃ : ∀ j, N ≤ j → Subsingleton (S.X₃.homology j)) :
    homologyEulerChar S.X₂ = homologyEulerChar S.X₁ + homologyEulerChar S.X₃ := by
  rw [homologyEulerChar_eq_sum _ N hN₁, homologyEulerChar_eq_sum _ N hN₂,
    homologyEulerChar_eq_sum _ N hN₃, ← Finset.sum_add_distrib]
  -- the ranks of the images of the connecting maps
  let x : ℕ → ℤ := fun
    | 0 => 0
    | j + 1 => (Module.finrank k (LinearMap.range (hS.δ (j + 1) j rfl).hom) : ℤ)
  let y : ℕ → ℤ := fun j => (Module.finrank k (LinearMap.range (homologyMap S.f j).hom) : ℤ)
  let z : ℕ → ℤ := fun j => (Module.finrank k (LinearMap.range (homologyMap S.g j).hom) : ℤ)
  have ha : ∀ j, (Module.finrank k (S.X₁.homology j) : ℤ) = y j + x (j + 1) := fun j => by
    have h := LinearMap.finrank_range_add_finrank_ker (homologyMap S.f j).hom
    rw [← (hS.homology_exact₁ (j + 1) j rfl).moduleCat_range_eq_ker] at h
    simp only [x, y]; exact_mod_cast h.symm
  have hb : ∀ j, (Module.finrank k (S.X₂.homology j) : ℤ) = z j + y j := fun j => by
    have h := LinearMap.finrank_range_add_finrank_ker (homologyMap S.g j).hom
    rw [← (hS.homology_exact₂ j).moduleCat_range_eq_ker] at h
    simp only [y, z]; exact_mod_cast h.symm
  have hc : ∀ j, (Module.finrank k (S.X₃.homology j) : ℤ) = x j + z j := fun j => by
    cases j with
    | zero =>
      have hepi : Epi (homologyMap S.g 0) := by
        have : Epi (S.g.f 0) := by
          have := hS.epi_g
          infer_instance
        exact epi_homologyMap_of_epi_of_not_rel _ 0 fun j hj => by
          simp only [ComplexShape.down_Rel] at hj; omega
      have hsurj : Function.Surjective (homologyMap S.g 0).hom :=
        (ModuleCat.epi_iff_surjective _).mp hepi
      simp only [x, z, zero_add]
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top]
    | succ j =>
      have h := LinearMap.finrank_range_add_finrank_ker (hS.δ (j + 1) j rfl).hom
      rw [← (hS.homology_exact₃ (j + 1) j rfl).moduleCat_range_eq_ker] at h
      simp only [x, z]; exact_mod_cast h.symm
  have hxN : x N = 0 := by
    cases N with
    | zero => rfl
    | succ N =>
      have := hN₃ (N + 1) le_rfl
      simp only [x]
      have hsub : Subsingleton (LinearMap.range (hS.δ (N + 1) N rfl).hom) := by
        refine ⟨fun a b => Subtype.ext ?_⟩
        obtain ⟨a, a', rfl⟩ := a
        obtain ⟨b, b', rfl⟩ := b
        rw [Subsingleton.elim a' b']
      rw [Module.finrank_zero_of_subsingleton]; rfl
  have htel := sum_alternating_telescope x N
  rw [hxN, mul_zero, sub_zero] at htel
  have : ∀ j ∈ Finset.range N,
      (-1) ^ j * (Module.finrank k (S.X₂.homology j) : ℤ) =
        (-1) ^ j * (Module.finrank k (S.X₁.homology j) : ℤ) +
          (-1) ^ j * (Module.finrank k (S.X₃.homology j) : ℤ) -
          (-1) ^ j * (x (j + 1) + x j) := fun j _ => by
    rw [ha, hb, hc]; ring
  rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, htel]
  simp [x]

/-- The Euler characteristic of a direct sum. -/
theorem homologyEulerChar_prod (A B : ChainComplex (ModuleCat.{w} k) ℕ) (N : ℕ)
    (hA : ∀ j, N ≤ j → Subsingleton (A.homology j)) (hB : ∀ j, N ≤ j → Subsingleton (B.homology j))
    (hfA : ∀ j, FiniteDimensional k (A.homology j))
    (hfB : ∀ j, FiniteDimensional k (B.homology j)) :
    homologyEulerChar (prodChainComplex A B) = homologyEulerChar A + homologyEulerChar B := by
  have hP : ∀ j, N ≤ j → Subsingleton ((prodChainComplex A B).homology j) := fun j hj => by
    have := hA j hj; have := hB j hj
    exact (homologyProdEquiv A B j).toEquiv.subsingleton
  rw [homologyEulerChar_eq_sum _ N hP, homologyEulerChar_eq_sum _ N hA,
    homologyEulerChar_eq_sum _ N hB, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(homologyProdEquiv A B j).finrank_eq, Module.finrank_prod]
  push_cast; ring

end Euler

end TopComb
