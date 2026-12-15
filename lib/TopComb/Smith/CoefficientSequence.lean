module

public import TopComb.Smith.Chains
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

@[expose] public section

/-!
# The coefficient sequence `0 → ℤ → ℤ → 𝔽_p → 0` on relative chains

For a prime `p`, multiplication by `p` and reduction mod `p` give a short exact sequence of chain
complexes of abelian groups

`0 → C(K, L; ℤ) → C(K, L; ℤ) → C(K, L; 𝔽_p) → 0`,

where `C(K, L; 𝔽_p)` is regarded as a complex of abelian groups by restriction of scalars
(`Smith.modPChainComplex`). Its long exact sequence in homology is Mathlib's
(`CategoryTheory.ShortComplex.ShortExact.homology_exact₁`, `homology_exact₂`, `homology_exact₃`,
connecting map `δ`), and the homology of `C(K, L; 𝔽_p)` as a complex of abelian groups is that of
`C(K, L; 𝔽_p)` (`Smith.modPHomologyIso`). Bredon uses the sequence in the proof of Theorem III.5.4
(p. 131): if `H_n(K, L; 𝔽_p) = 0`, multiplication by `p` on `H_n(K, L; ℤ)` is onto
(`Smith.surjective_smul_of_subsingleton_modP`).
-/

noncomputable section

open Finset Finsupp CategoryTheory CategoryTheory.Limits TauCeti AbstractSimplicialComplex

namespace TopComb.Smith

universe u

variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
  {L : PreAbstractSimplicialComplex ι} (p : ℕ) [Fact p.Prime]

/-- Restriction of scalars from `𝔽_p` to `ℤ`. -/
abbrev restrictModP : ModuleCat.{u} (ZMod p) ⥤ ModuleCat.{u} ℤ :=
  ModuleCat.restrictScalars (Int.castRingHom (ZMod p))

variable (K L) in
/-- The chains `C(K, L; 𝔽_p)` as a complex of abelian groups. -/
abbrev modPChainComplex : ChainComplex (ModuleCat.{u} ℤ) ℕ :=
  ((restrictModP p).mapHomologicalComplex _).obj (relChainComplex K L (ZMod p))

/-- Reduction mod `p` of the coefficients, `C_n(K, L; ℤ) → C_n(K, L; 𝔽_p)`. -/
def reduction (n : ℕ) : RelChain K L ℤ n →+ RelChain K L (ZMod p) n :=
  Finsupp.mapRange.addMonoidHom (Int.castAddHom (ZMod p))

omit [LinearOrder ι] [Fact p.Prime] in
@[simp]
theorem reduction_apply (n : ℕ) (x : RelChain K L ℤ n) (c : RelCell K L n) :
    reduction p n x c = ((x c : ℤ) : ZMod p) :=
  rfl

omit [LinearOrder ι] [Fact p.Prime] in
theorem reduction_single {n : ℕ} (c : RelCell K L n) (r : ℤ) :
    reduction p n (single c r) = single c ((r : ℤ) : ZMod p) :=
  Finsupp.mapRange_single (hf := map_zero _)

omit [Fact p.Prime] in
/-- Reduction commutes with the boundaries. -/
theorem reduction_boundary (n : ℕ) (x : RelChain K L ℤ (n + 1)) :
    reduction p n (RelChain.boundary ℤ n x) =
      RelChain.boundary (ZMod p) n (reduction p (n + 1) x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | single c r =>
    rw [reduction_single, RelChain.boundary_single, RelChain.boundary_single]
    ext d
    simp only [reduction_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply,
      RelChain.proj_apply, Finsupp.single_apply, smul_eq_mul]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp

/-- Reduction mod `p` as a `ℤ`-linear map into the chains of `C(K, L; 𝔽_p)` regarded as an abelian
group. -/
def reductionLinearMap (n : ℕ) : RelChain K L ℤ n →ₗ[ℤ] (modPChainComplex K L p).X n where
  toFun := reduction p n
  map_add' := map_add _
  map_smul' z x := by
    change reduction p n (z • x) = (Int.castRingHom (ZMod p) z) • reduction p n x
    ext c
    simp

omit [LinearOrder ι] [Fact p.Prime] in
theorem reduction_smul_p (n : ℕ) (x : RelChain K L ℤ n) : reduction p n (p • x) = 0 := by
  ext c
  simp

omit [LinearOrder ι] [Fact p.Prime] in
theorem exists_smul_eq_of_reduction_eq_zero (n : ℕ) (x : RelChain K L ℤ n)
    (hx : reduction p n x = 0) : ∃ y : RelChain K L ℤ n, p • y = x := by
  have hdvd : ∀ c, (p : ℤ) ∣ x c := fun c => by
    have := congrArg (fun y : RelChain K L (ZMod p) n => y c) hx
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp this
  refine ⟨Finsupp.mapRange (fun z : ℤ => z / p) (by simp) x, ?_⟩
  ext c
  simp only [Finsupp.smul_apply, Finsupp.mapRange_apply, nsmul_eq_mul]
  exact Int.mul_ediv_cancel' (hdvd c)

omit [LinearOrder ι] in
theorem smul_p_injective (n : ℕ) :
    Function.Injective fun x : RelChain K L ℤ n => p • x := by
  have hp : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  intro x y hxy
  ext c
  have := congrArg (fun z : RelChain K L ℤ n => z c) hxy
  simp only [Finsupp.smul_apply, nsmul_eq_mul] at this
  exact mul_left_cancel₀ hp this

omit [LinearOrder ι] in
theorem reduction_surjective (n : ℕ) : Function.Surjective (reduction (K := K) (L := L) p n) := by
  intro y
  refine ⟨Finsupp.mapRange (fun z : ZMod p => (z.val : ℤ)) (by simp) y, ?_⟩
  ext c
  simp

/-- Reduction mod `p` as a chain map `C(K, L; ℤ) → C(K, L; 𝔽_p)`. -/
def reductionChainMap : relChainComplex K L ℤ ⟶ modPChainComplex K L p where
  f n := ConcreteCategory.ofHom (C := ModuleCat ℤ) (reductionLinearMap p n)
  comm' i j h := by
    obtain rfl : j + 1 = i := h
    ext x
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, Functor.mapHomologicalComplex_obj_d,
      relChainComplex_d]
    exact (reduction_boundary p j x).symm

variable (K L) in
/-- The coefficient sequence `0 → C(K, L; ℤ) → C(K, L; ℤ) → C(K, L; 𝔽_p) → 0`: multiplication by
`p`, then reduction mod `p`. -/
def coefficientShortComplex : ShortComplex (ChainComplex (ModuleCat.{u} ℤ) ℕ) :=
  ShortComplex.mk (p • 𝟙 (relChainComplex K L ℤ)) (reductionChainMap p) (by
    ext n x
    simp only [HomologicalComplex.comp_f, HomologicalComplex.nsmul_f_apply,
      HomologicalComplex.id_f, ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_nsmul,
      ModuleCat.hom_id, LinearMap.smul_apply, LinearMap.id_apply, HomologicalComplex.zero_f,
      ModuleCat.hom_zero, LinearMap.zero_apply]
    exact reduction_smul_p p n x)

/-- **The coefficient sequence is short exact.** -/
theorem coefficientShortComplex_shortExact : (coefficientShortComplex K L p).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n => ?_
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.moduleCat_exact_iff]
    exact fun x hx => exists_smul_eq_of_reduction_eq_zero p n x hx
  · rw [ModuleCat.mono_iff_injective]
    exact smul_p_injective p n
  · rw [ModuleCat.epi_iff_surjective]
    exact reduction_surjective p n

/-- The homology of `C(K, L; 𝔽_p)` as a complex of abelian groups is `H_n(K, L; 𝔽_p)`. -/
def modPHomologyIso (n : ℕ) :
    (modPChainComplex K L p).homology n ≅
      (restrictModP p).obj ((relChainComplex K L (ZMod p)).homology n) :=
  ((relChainComplex K L (ZMod p)).sc n).mapHomologyIso (restrictModP p)

/-- Bredon, p. 131: if `H_n(K, L; 𝔽_p) = 0`, then multiplication by `p` on `H_n(K, L; ℤ)` is
onto, by the exact sequence `H_n(ℤ) → H_n(ℤ) → H_n(𝔽_p)`. -/
theorem surjective_smul_of_subsingleton_modP (n : ℕ)
    (h : Subsingleton ((relChainComplex K L (ZMod p)).homology n)) :
    Function.Surjective fun x : (relChainComplex K L ℤ).homology n => p • x := by
  have hzero : IsZero ((modPChainComplex K L p).homology n) := by
    refine IsZero.of_iso ?_ (modPHomologyIso p n)
    rw [ModuleCat.isZero_iff_subsingleton]
    exact h
  have hex := (coefficientShortComplex_shortExact (K := K) (L := L) p).homology_exact₂ n
  have hepi : Epi (HomologicalComplex.homologyMap (coefficientShortComplex K L p).f n) :=
    hex.epi_f (hzero.eq_of_tgt _ _)
  have hsurj := (ModuleCat.epi_iff_surjective _).mp hepi
  intro y
  obtain ⟨x, hx⟩ := hsurj y
  refine ⟨x, ?_⟩
  rw [← hx]
  have hmap : HomologicalComplex.homologyMap (p • 𝟙 (relChainComplex K L ℤ)) n = p • 𝟙 _ := by
    change (HomologicalComplex.homologyFunctor _ _ n).map (p • 𝟙 _) = _
    rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]
    rfl
  change _ = (HomologicalComplex.homologyMap (p • 𝟙 (relChainComplex K L ℤ)) n).hom x
  rw [hmap]
  rfl

end TopComb.Smith
