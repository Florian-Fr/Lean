module

public import TopComb.LoopHomology.CubicalSwap
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Prism

/-!
# Normalized cubical chains supported in a subset

For a subset `S` of a space `Y` and an integer `m`, the chains of degree `m` supported in `S` form a
submodule of the direct sum `⨁ₙ Nₙ(Y; R)` of the normalized cubical chains.  It is spanned by the
cubes of dimension `m` with image in `S`, and it is the image of the chains of the subspace `S`.
The submodule is compatible with the differential, push-forwards, pairings, prisms and the operator
`TopComb.LoopHomology.crossSwap`.

## Main definitions

* `TopComb.LoopHomology.chainsIn R S m`: the chains of degree `m` supported in `S`.
* `TopComb.LoopHomology.sumPrism R H`: the prism operator of a homotopy on the direct sums.

## Main results

* `TopComb.LoopHomology.mem_chainsIn_natCast_iff`: the chains supported in `S` are the push-forwards
  of the chains of the subspace `S`.
* `TopComb.LoopHomology.sumPairing_mem_chainsIn`, `TopComb.LoopHomology.sumPrism_mem_chainsIn` and
  `TopComb.LoopHomology.crossSwap_mem_chainsIn`: the operators preserve supports.
* `TopComb.LoopHomology.exists_mem_chainsIn_of_isCompact_subset`: subsets absorbing the compact
  subsets support every chain.
-/

@[expose] public section

noncomputable section

open TauCeti DirectSum NormalizedCubicalChain

namespace TopComb.LoopHomology

section Basic

variable (R : Type*) [CommRing R] {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z]

/-- The normalized cubical chains of degree `m` supported in `S`, as a submodule of the direct sum
of the chains of all degrees: the span of the cubes of dimension `m` with image in `S`. -/
def chainsIn (S : Set Y) (m : ℤ) : Submodule R (normalizedCubicalChainAlgebra Y R) :=
  Submodule.span R {x | ∃ (n : ℕ) (c : SingularCube Y n), (n : ℤ) = m ∧ Set.range c ⊆ S ∧
    x = cubicalChainLof Y R n (ofCube Y R c)}

variable {R}

/-- A cube with image in `S` is supported in `S`. -/
theorem lof_ofCube_mem_chainsIn {S : Set Y} {n : ℕ} {m : ℤ} (hm : (n : ℤ) = m)
    {c : SingularCube Y n} (hc : ∀ t, c t ∈ S) :
    cubicalChainLof Y R n (ofCube Y R c) ∈ chainsIn R S m :=
  Submodule.subset_span ⟨n, c, hm, by rintro _ ⟨t, rfl⟩; exact hc t, rfl⟩

/-- Induction on the chains supported in `S`: it suffices to treat cubes. -/
theorem chainsIn_induction {S : Set Y} {m : ℤ} {P : normalizedCubicalChainAlgebra Y R → Prop}
    (zero : P 0) (add : ∀ a b, P a → P b → P (a + b)) (smul : ∀ (r : R) a, P a → P (r • a))
    (cube : ∀ (n : ℕ) (c : SingularCube Y n), (n : ℤ) = m → (∀ t, c t ∈ S) →
      P (cubicalChainLof Y R n (ofCube Y R c)))
    {x : normalizedCubicalChainAlgebra Y R} (hx : x ∈ chainsIn R S m) : P x := by
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨n, c, hn, hc, rfl⟩ := h
    exact cube n c hn fun t ↦ hc ⟨t, rfl⟩
  | zero => exact zero
  | add a b _ _ ha hb => exact add a b ha hb
  | smul r a _ ha => exact smul r a ha

/-- A linear map that sends the cubes in `S` into a submodule sends the chains supported in `S`
into it. -/
theorem map_mem_of_mem_chainsIn {M : Type*} [AddCommGroup M] [Module R M]
    (f : normalizedCubicalChainAlgebra Y R →ₗ[R] M) (N : Submodule R M) {S : Set Y} {m : ℤ}
    (cube : ∀ (n : ℕ) (c : SingularCube Y n), (n : ℤ) = m → (∀ t, c t ∈ S) →
      f (cubicalChainLof Y R n (ofCube Y R c)) ∈ N)
    {x : normalizedCubicalChainAlgebra Y R} (hx : x ∈ chainsIn R S m) : f x ∈ N :=
  chainsIn_induction (P := fun x ↦ f x ∈ N) (by simp)
    (fun a b ha hb ↦ by rw [map_add]; exact add_mem ha hb)
    (fun r a ha ↦ by rw [map_smul]; exact N.smul_mem r ha) cube hx

/-- The supported chains increase with the subset. -/
theorem chainsIn_mono {S T : Set Y} (h : S ⊆ T) (m : ℤ) : chainsIn R S m ≤ chainsIn R T m :=
  fun _ hx ↦ map_mem_of_mem_chainsIn LinearMap.id _
    (fun _ _ hn hc ↦ lof_ofCube_mem_chainsIn hn fun t ↦ h (hc t)) hx

/-- There are no chains of negative degree. -/
theorem chainsIn_of_neg (S : Set Y) {m : ℤ} (hm : m < 0) : chainsIn R S m = ⊥ :=
  Submodule.span_eq_bot.2 fun _ ⟨n, _, hn, _⟩ ↦ absurd hn (by omega)

/-- A chain of dimension `n` pushed forward from the subspace `S` is supported in `S`. -/
theorem lof_map_subtypeVal_mem_chainsIn {S : Set Y} {n : ℕ} (c : NormalizedCubicalChain S R n) :
    cubicalChainLof Y R n (map R (ContinuousMap.subtypeVal S) n c) ∈ chainsIn R S n := by
  induction c using NormalizedCubicalChain.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add]; exact add_mem ha hb
  | smul r a ha => rw [map_smul, map_smul]; exact Submodule.smul_mem _ r ha
  | ofCube c =>
    rw [map_ofCube]
    exact lof_ofCube_mem_chainsIn rfl fun t ↦ (c t).2

/-- The chains supported in `S` are the push-forwards of the chains of the subspace `S`. -/
theorem mem_chainsIn_natCast_iff {S : Set Y} {n : ℕ} {x : normalizedCubicalChainAlgebra Y R} :
    x ∈ chainsIn R S n ↔ ∃ c : NormalizedCubicalChain S R n,
      x = cubicalChainLof Y R n (map R (ContinuousMap.subtypeVal S) n c) := by
  refine ⟨fun hx ↦ ?_, fun ⟨c, hc⟩ ↦ hc ▸ lof_map_subtypeVal_mem_chainsIn c⟩
  refine chainsIn_induction (P := fun x ↦ ∃ c : NormalizedCubicalChain S R n,
    x = cubicalChainLof Y R n (map R (ContinuousMap.subtypeVal S) n c))
    ⟨0, by simp⟩ ?_ ?_ (fun k c hk hc ↦ ?_) hx
  · rintro _ _ ⟨c, rfl⟩ ⟨c', rfl⟩
    exact ⟨c + c', by simp⟩
  · rintro r _ ⟨c, rfl⟩
    exact ⟨r • c, by simp⟩
  · obtain rfl : k = n := by exact_mod_cast hk
    exact ⟨ofCube S R ⟨fun t ↦ ⟨c t, hc t⟩, by fun_prop⟩, by rw [map_ofCube]; rfl⟩

/-- Every chain of dimension `n` is supported in the whole space. -/
theorem lof_mem_chainsIn_univ {n : ℕ} (c : NormalizedCubicalChain Y R n) :
    cubicalChainLof Y R n c ∈ chainsIn R (Set.univ : Set Y) n := by
  induction c using NormalizedCubicalChain.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add]; exact add_mem ha hb
  | smul r a ha => rw [map_smul]; exact Submodule.smul_mem _ r ha
  | ofCube _ => exact lof_ofCube_mem_chainsIn rfl fun _ ↦ Set.mem_univ _

/-- A chain supported in `S` is a homogeneous chain. -/
theorem exists_lof_eq_of_mem_chainsIn {S : Set Y} {n : ℕ} {x : normalizedCubicalChainAlgebra Y R}
    (hx : x ∈ chainsIn R S n) : ∃ c : NormalizedCubicalChain Y R n, x = cubicalChainLof Y R n c :=
  let ⟨_, hc⟩ := mem_chainsIn_natCast_iff.1 hx
  ⟨_, hc⟩

/-- The chains supported in `S` are homogeneous for the grading of the direct sum. -/
theorem chainsIn_le_grading (S : Set Y) (m : ℤ) : chainsIn R S m ≤ cubicalChainGrading Y R (-m) :=
  fun _ hx ↦ map_mem_of_mem_chainsIn LinearMap.id _
    (fun _ _ hn _ ↦ hn ▸ cubicalChainLof_mem Y R _) hx

/-- The differential preserves supports. -/
theorem differential_mem_chainsIn {S : Set Y} {m : ℤ} {x : normalizedCubicalChainAlgebra Y R}
    (hx : x ∈ chainsIn R S m) : cubicalChainDifferential Y R x ∈ chainsIn R S (m - 1) := by
  refine map_mem_of_mem_chainsIn (cubicalChainDifferential Y R) _ (fun n c hn hc ↦ ?_) hx
  rcases n with _ | n
  · rw [cubicalChainDifferential_lof_zero]
    exact zero_mem _
  · rw [cubicalChainDifferential_lof_succ, boundary_ofCube, map_sum]
    refine sum_mem fun i _ ↦ ?_
    rw [map_smul, map_sub]
    refine Submodule.smul_mem _ _ (sub_mem ?_ ?_) <;>
      exact lof_ofCube_mem_chainsIn (by push_cast at hn; omega) fun t ↦ by
        rw [SingularCube.face_apply]; exact hc _

/-- A map sending `S` into `T` sends the chains supported in `S` to chains supported in `T`. -/
theorem sumMap_mem_chainsIn {f : C(X, Y)} {S : Set X} {T : Set Y} (hf : Set.MapsTo f S T) {m : ℤ}
    {x : normalizedCubicalChainAlgebra X R} (hx : x ∈ chainsIn R S m) :
    cubicalChainSumMap R f x ∈ chainsIn R T m := by
  refine map_mem_of_mem_chainsIn (cubicalChainSumMap R f) _ (fun n c hn hc ↦ ?_) hx
  rw [cubicalChainSumMap_lof, map_ofCube]
  exact lof_ofCube_mem_chainsIn hn fun t ↦ hf (hc t)

/-- Maps that agree on `S` have the same push-forward on the chains supported in `S`. -/
theorem sumMap_congr {f g : C(X, Y)} {S : Set X} (hf : Set.EqOn f g S) {m : ℤ}
    {x : normalizedCubicalChainAlgebra X R} (hx : x ∈ chainsIn R S m) :
    cubicalChainSumMap R f x = cubicalChainSumMap R g x := by
  rw [← sub_eq_zero, ← LinearMap.sub_apply, ← Submodule.mem_bot R]
  refine map_mem_of_mem_chainsIn (cubicalChainSumMap R f - cubicalChainSumMap R g) ⊥
    (fun n c _ hc ↦ ?_) hx
  rw [LinearMap.sub_apply, cubicalChainSumMap_lof, cubicalChainSumMap_lof, map_ofCube, map_ofCube,
    show f.comp c = g.comp c from ContinuousMap.ext fun t ↦ hf (hc t), sub_self]
  exact zero_mem _

/-- The pairing of a map sending `S × T` into `U` sends chains supported in `S` and in `T` to a
chain supported in `U`. -/
theorem sumPairing_mem_chainsIn {f : C(X × Y, Z)} {S : Set X} {T : Set Y} {U : Set Z}
    (hf : ∀ x ∈ S, ∀ y ∈ T, f (x, y) ∈ U) {m n : ℤ} {a : normalizedCubicalChainAlgebra X R}
    {b : normalizedCubicalChainAlgebra Y R} (ha : a ∈ chainsIn R S m) (hb : b ∈ chainsIn R T n) :
    cubicalChainSumPairing R f a b ∈ chainsIn R U (m + n) := by
  refine map_mem_of_mem_chainsIn ((cubicalChainSumPairing R f).flip b) _ (fun p c hp hc ↦ ?_) ha
  rw [LinearMap.flip_apply]
  refine map_mem_of_mem_chainsIn (cubicalChainSumPairing R f _) _ (fun q d hq hd ↦ ?_) hb
  rw [cubicalChainSumPairing_lof_lof, crossProduct_ofCube, map_ofCube]
  refine lof_ofCube_mem_chainsIn (by push_cast; omega) fun t ↦ ?_
  rw [ContinuousMap.comp_apply, SingularCube.crossProduct_apply]
  exact hf _ (hc _) _ (hd _)

/-- If `S * T ⊆ U` in a topological monoid, then products of chains supported in `S` and in `T` are
supported in `U`. -/
theorem mul_mem_chainsIn [Monoid Y] [ContinuousMul Y] {S T U : Set Y}
    (h : ∀ x ∈ S, ∀ y ∈ T, x * y ∈ U) {m n : ℤ} {a b : normalizedCubicalChainAlgebra Y R}
    (ha : a ∈ chainsIn R S m) (hb : b ∈ chainsIn R T n) : a * b ∈ chainsIn R U (m + n) := by
  rw [← cubicalChainSumPairing_mulMap]
  exact sumPairing_mem_chainsIn (f := mulMap Y)
    (fun x hx y hy ↦ by rw [mulMap_apply]; exact h x hx y hy) ha hb

/-- The unit is supported in every subset that contains the unit of the monoid. -/
theorem one_mem_chainsIn [Monoid Y] {S : Set Y} (h : (1 : Y) ∈ S) :
    (1 : normalizedCubicalChainAlgebra Y R) ∈ chainsIn R S 0 := by
  rw [← cubicalChainLof_one, one_def]
  exact lof_ofCube_mem_chainsIn rfl fun _ ↦ by rwa [SingularCube.point_apply]

/-- If every compact subset of `Y` lies in some member of an increasing sequence of subsets, then
every homogeneous chain is supported in all large members of the sequence. -/
theorem exists_mem_chainsIn_of_isCompact_subset {S : ℕ → Set Y} (hS : Monotone S)
    (hK : ∀ K : Set Y, IsCompact K → ∃ l, K ⊆ S l) {m : ℤ} {x : normalizedCubicalChainAlgebra Y R}
    (hx : x ∈ chainsIn R (Set.univ : Set Y) m) : ∃ l, x ∈ chainsIn R (S l) m := by
  refine chainsIn_induction (P := fun x ↦ ∃ l, x ∈ chainsIn R (S l) m)
    ⟨0, zero_mem _⟩ ?_ (fun r a ha ↦ ha.imp fun _ h ↦ Submodule.smul_mem _ r h)
    (fun n c hn _ ↦ ?_) hx
  · rintro a b ⟨k, hk⟩ ⟨l, hl⟩
    exact ⟨max k l, add_mem (chainsIn_mono (hS (le_max_left _ _)) _ hk)
      (chainsIn_mono (hS (le_max_right _ _)) _ hl)⟩
  · obtain ⟨l, hl⟩ := hK _ (isCompact_range c.continuous)
    exact ⟨l, lof_ofCube_mem_chainsIn hn fun t ↦ hl ⟨t, rfl⟩⟩

end Basic

section Prism

universe u

variable (R : Type*) [CommRing R] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {f g : C(X, Y)}

/-- The prism operator of a homotopy, on the direct sums of normalized cubical chains. -/
def sumPrism (H : f.Homotopy g) :
    normalizedCubicalChainAlgebra X R →ₗ[R] normalizedCubicalChainAlgebra Y R :=
  (cubicalChainModuleEquiv Y Unit R).toLinearMap ∘ₗ cubicalChainModulePrism R H ∘ₗ
    (cubicalChainModuleEquiv X Unit R).symm.toLinearMap

variable {R}

/-- The prism operator on a homogeneous chain. -/
theorem sumPrism_lof (H : f.Homotopy g) {n : ℕ} (c : NormalizedCubicalChain X R n) :
    sumPrism R H (cubicalChainLof X R n c) =
      cubicalChainLof Y R (n + 1) (NormalizedCubicalChain.prism R H n c) := by
  rw [sumPrism, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.coe_coe, cubicalChainModuleEquiv_symm_lof, cubicalChainModulePrism_lof,
    cubicalChainModuleEquiv_lof]

/-- The prism operator is a chain homotopy between the push-forwards of the two maps. -/
theorem differential_sumPrism (H : f.Homotopy g) (x : normalizedCubicalChainAlgebra X R) :
    cubicalChainDifferential Y R (sumPrism R H x) +
        sumPrism R H (cubicalChainDifferential X R x) =
      cubicalChainSumMap R g x - cubicalChainSumMap R f x := by
  have h := congrArg (cubicalChainModuleEquiv Y Unit R)
    (cubicalChainModuleDifferential_prism_add_prism_differential (R := R) (G := Unit) H
      ((cubicalChainModuleEquiv X Unit R).symm x))
  rw [map_add, map_sub, cubicalChainModuleEquiv_differential, cubicalChainModuleEquiv_linearMap,
    cubicalChainModuleEquiv_linearMap, LinearEquiv.apply_symm_apply,
    ← cubicalChainModuleEquiv_symm_differential] at h
  exact h

/-- The prism of a homotopy that maps `S` into `T` at all times sends chains supported in `S` to
chains supported in `T`. -/
theorem sumPrism_mem_chainsIn (H : f.Homotopy g) {S : Set X} {T : Set Y}
    (hH : ∀ t, ∀ x ∈ S, H (t, x) ∈ T) {m : ℤ} {x : normalizedCubicalChainAlgebra X R}
    (hx : x ∈ chainsIn R S m) : sumPrism R H x ∈ chainsIn R T (m + 1) := by
  refine map_mem_of_mem_chainsIn (sumPrism R H) _ (fun n c hn hc ↦ ?_) hx
  rw [sumPrism_lof, prism_ofCube, map_neg]
  exact neg_mem (lof_ofCube_mem_chainsIn (by push_cast; omega) fun t ↦ by
    rw [SingularCube.prism_apply]; exact hH _ _ (hc _))

end Prism

section Swap

universe u

variable {R : Type u} [CommRing R] {X Y : TopCat.{u}}

/-- The operator `crossSwap` preserves supports. -/
theorem crossSwap_mem_chainsIn {S : Set X} {T : Set Y} {m n : ℤ}
    {a : normalizedCubicalChainAlgebra X R} {b : normalizedCubicalChainAlgebra Y R}
    (ha : a ∈ chainsIn R S m) (hb : b ∈ chainsIn R T n) :
    crossSwap R X Y a b ∈ chainsIn R (S ×ˢ T) (m + n + 1) := by
  rcases lt_or_ge m 0 with hm | hm
  · rw [chainsIn_of_neg S hm, Submodule.mem_bot] at ha
    rw [ha, map_zero, LinearMap.zero_apply]
    exact zero_mem _
  rcases lt_or_ge n 0 with hn | hn
  · rw [chainsIn_of_neg T hn, Submodule.mem_bot] at hb
    rw [hb, map_zero]
    exact zero_mem _
  lift m to ℕ using hm
  lift n to ℕ using hn
  obtain ⟨a, rfl⟩ := mem_chainsIn_natCast_iff.1 ha
  obtain ⟨b, rfl⟩ := mem_chainsIn_natCast_iff.1 hb
  let i : TopCat.of S ⟶ X := TopCat.ofHom (ContinuousMap.subtypeVal S)
  let j : TopCat.of T ⟶ Y := TopCat.ofHom (ContinuousMap.subtypeVal T)
  have h := crossSwap_map R i j (cubicalChainLof S R m a) (cubicalChainLof T R n b)
  rw [cubicalChainSumMap_lof, cubicalChainSumMap_lof] at h
  refine h ▸ ?_
  rw [crossSwap_lof_lof R _ _ rfl]
  exact sumMap_mem_chainsIn (S := Set.univ) (f := i.hom.prodMap j.hom)
    (fun x _ ↦ Set.mk_mem_prod x.1.2 x.2.2) (lof_mem_chainsIn_univ _)

end Swap

end TopComb.LoopHomology
