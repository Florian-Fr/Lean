module

public import GeodesicComplexity.Defs
public import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial

@[expose] public section

/-!
# Strata of quotients of compact sets given by polynomial sign tests

Let `q` be a continuous map from `ℝ^d` to a Hausdorff space `Y` that maps a compact set `K` onto
`Y`, and let `s : Y → ℝ^d` be a section of `q` such that `s ∘ q` is on `K` one of finitely many
polynomial maps, depending on the signs of finitely many polynomials. Then `Y` is the disjoint
union of `d + 1` locally closed sets on which `s` is continuous and the signs of the values of
finitely many given polynomials at `s y` are locally constant
(`GeodesicComplexity.exists_strata_of_section`).

The sets are differences of consecutive closed sets, which are images of the real zero loci in `K`
of finitely many prime ideals of increasing height.
-/

noncomputable section

namespace GeodesicComplexity

open Set Filter Topology MvPolynomial

variable {d : ℕ}

/-- The values of the polynomials `f i` at two points have the same signs. -/
def SameSigns {ι : Type*} (f : ι → MvPolynomial (Fin d) ℝ) (y x : Fin d → ℝ) : Prop :=
  ∀ i, (eval y (f i) = 0 ↔ eval x (f i) = 0) ∧ (eval y (f i) ≤ 0 ↔ eval x (f i) ≤ 0)

namespace PolynomialStrata

variable {ι : Type*} (f : ι → MvPolynomial (Fin d) ℝ)

private def cutPrimes : ℕ → Set (Ideal (MvPolynomial (Fin d) ℝ))
  | 0 => {⊥}
  | n + 1 => ⋃ P ∈ cutPrimes n, ⋃ i : ι, ⋃ (_ : f i ∉ P), (P ⊔ Ideal.span {f i}).minimalPrimes

private theorem finite_cutPrimes [Finite ι] (n : ℕ) : (cutPrimes f n).Finite := by
  induction n with
  | zero => exact finite_singleton _
  | succ n ih =>
    rw [cutPrimes]
    exact ih.biUnion fun P _ ↦ finite_iUnion fun i ↦ finite_iUnion fun _ ↦
      Ideal.finite_minimalPrimes_of_isNoetherianRing _ _

private theorem le_height_of_mem (n : ℕ) {P : Ideal (MvPolynomial (Fin d) ℝ)}
    (h : P ∈ cutPrimes f n) : P.IsPrime ∧ n ≤ P.height := by
  induction n generalizing P with
  | zero =>
    obtain rfl : P = ⊥ := h
    exact ⟨inferInstance, by simp⟩
  | succ n ih =>
    simp only [cutPrimes, mem_iUnion] at h
    obtain ⟨Q, hQ, i, hi, hP⟩ := h
    obtain ⟨hprime, hht⟩ := ih hQ
    have hp : P.IsPrime := hP.isPrime
    have hsub : Q < P := lt_of_le_not_ge (le_sup_left.trans hP.le) fun he ↦ hi <|
      (Ideal.span_singleton_le_iff_mem _).1 (le_sup_right.trans (hP.le.trans he))
    refine ⟨hp, ?_⟩
    rw [Nat.cast_succ]
    exact (add_le_add hht le_rfl).trans (Ideal.height_add_one_le_of_lt_of_isPrime hsub)

private theorem cutPrimes_eq_empty : cutPrimes f (d + 1) = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun P hP ↦ ?_
  obtain ⟨hp, hht⟩ := le_height_of_mem f _ hP
  have hb := (WithBot.coe_le_coe.2 hht).trans (Ideal.height_le_ringKrullDim_of_isPrime (I := P))
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    zero_add, Nat.card_eq_fintype_card, Fintype.card_fin] at hb
  have hb' : ((d + 1 : ℕ) : ℕ∞) ≤ (d : ℕ∞) := by exact_mod_cast hb
  have := Nat.cast_le.1 hb'
  omega

private def zeroLocus (P : Ideal (MvPolynomial (Fin d) ℝ)) : Set (Fin d → ℝ) :=
  {x | P ≤ RingHom.ker (eval x)}

private theorem isClosed_zeroLocus (P : Ideal (MvPolynomial (Fin d) ℝ)) :
    IsClosed (zeroLocus P) := by
  have he : zeroLocus P = ⋂ p ∈ P, {x | eval x p = 0} := by
    ext x
    simp only [zeroLocus, mem_ofPred_eq, mem_iInter]
    exact ⟨fun h p hp ↦ RingHom.mem_ker.1 (h hp), fun h p hp ↦ RingHom.mem_ker.2 (h p hp)⟩
  rw [he]
  exact isClosed_iInter fun p ↦ isClosed_iInter fun _ ↦
    isClosed_eq (continuous_eval p) continuous_const

variable {Y : Type*} [TopologicalSpace Y] (K : Set (Fin d → ℝ)) (q : (Fin d → ℝ) → Y)

private def layer (n : ℕ) : Set Y := ⋃ P ∈ cutPrimes f n, q '' (K ∩ zeroLocus P)

variable {K q}

private theorem isClosed_layer [Finite ι] [T2Space Y] (hK : IsCompact K) (hq : Continuous q)
    (n : ℕ) : IsClosed (layer f K q n) :=
  (finite_cutPrimes f n).isClosed_biUnion fun P _ ↦
    ((hK.inter_right (isClosed_zeroLocus P)).image hq).isClosed

omit [TopologicalSpace Y] in
private theorem layer_antitone : Antitone (layer f K q) := by
  refine antitone_nat_of_succ_le fun n x hx ↦ ?_
  simp only [layer, cutPrimes, mem_iUnion] at hx
  obtain ⟨P, ⟨Q, hQ, i, _, hP⟩, z, ⟨hzK, hz⟩, rfl⟩ := hx
  exact mem_biUnion hQ ⟨z, ⟨hzK, (le_sup_left.trans hP.le).trans hz⟩, rfl⟩

omit [TopologicalSpace Y] in
private theorem layer_zero (hcover : ∀ y, ∃ z ∈ K, q z = y) (y : Y) : y ∈ layer f K q 0 := by
  obtain ⟨z, hz, rfl⟩ := hcover y
  exact mem_biUnion (show (⊥ : Ideal (MvPolynomial (Fin d) ℝ)) ∈ cutPrimes f 0 from rfl)
    ⟨z, ⟨hz, (bot_le : ⊥ ≤ RingHom.ker (eval z))⟩, rfl⟩

private def stratum (n : ℕ) : Set Y := layer f K q n \ layer f K q (n + 1)

omit [TopologicalSpace Y] in
private theorem isPartition_stratum (hcover : ∀ y, ∃ z ∈ K, q z = y) :
    IsPartition (fun j : Fin (d + 1) ↦ stratum f (K := K) (q := q) j) := by
  classical
  refine ⟨fun j k h ↦ Set.disjoint_left.2 fun x hx hy ↦ ?_, Set.eq_univ_of_forall fun x ↦ ?_⟩
  · rcases lt_or_gt_of_ne h with hj | hk
    · exact hx.2 (layer_antitone f (show j.val + 1 ≤ k.val from hj) hy.1)
    · exact hy.2 (layer_antitone f (show k.val + 1 ≤ j.val from hk) hx.1)
  · have hlast : x ∉ layer f K q (d + 1) := by simp [layer, cutPrimes_eq_empty]
    have h : ∃ n, x ∉ layer f K q (n + 1) := ⟨d, hlast⟩
    have hl : Nat.find h ≤ d := Nat.find_min' h hlast
    refine mem_iUnion.2 ⟨⟨Nat.find h, by omega⟩, ?_, Nat.find_spec h⟩
    change x ∈ layer f K q (Nat.find h)
    rcases Nat.eq_zero_or_pos (Nat.find h) with hn | hn
    · rw [hn]
      exact layer_zero f hcover x
    · have hmem := not_not.1 (Nat.find_min h (show Nat.find h - 1 < Nat.find h by omega))
      rwa [Nat.sub_add_cancel hn] at hmem

omit [TopologicalSpace Y] in
/-- A test polynomial that vanishes at a point over the stratum belongs to every prime of the
corresponding level whose zero locus contains the point. -/
private theorem mem_of_eval_eq_zero {n : ℕ} {z : Fin d → ℝ} (hzK : z ∈ K)
    (hx : q z ∉ layer f K q (n + 1)) {P : Ideal (MvPolynomial (Fin d) ℝ)}
    (hp : P ∈ cutPrimes f n) (hz : z ∈ zeroLocus P) {i : ι} (hi : eval z (f i) = 0) : f i ∈ P := by
  by_contra h
  have hsub : P ⊔ Ideal.span {f i} ≤ RingHom.ker (eval z) :=
    sup_le hz ((Ideal.span_singleton_le_iff_mem _).2 (RingHom.mem_ker.2 hi))
  have : (RingHom.ker (eval z)).IsPrime := RingHom.ker_isPrime _
  obtain ⟨Q, hQ, he⟩ := Ideal.exists_minimalPrimes_le hsub
  refine hx (mem_biUnion (x := Q) ?_ ⟨z, ⟨hzK, he⟩, rfl⟩)
  simp only [cutPrimes, mem_iUnion]
  exact ⟨P, hp, i, h, hQ⟩

omit [TopologicalSpace Y] in
private theorem eventually_sameSigns [Finite ι] {n : ℕ} {z : Fin d → ℝ} (hzK : z ∈ K)
    (hx : q z ∉ layer f K q (n + 1)) {P : Ideal (MvPolynomial (Fin d) ℝ)}
    (hp : P ∈ cutPrimes f n) (hz : z ∈ zeroLocus P) :
    ∀ᶠ y in 𝓝 z, y ∈ zeroLocus P → SameSigns f y z := by
  have h : ∀ i, ∀ᶠ y in 𝓝 z, y ∈ zeroLocus P →
      (eval y (f i) = 0 ↔ eval z (f i) = 0) ∧ (eval y (f i) ≤ 0 ↔ eval z (f i) ≤ 0) := by
    intro i
    have hc := (continuous_eval (f i)).continuousAt (x := z)
    rcases lt_trichotomy (eval z (f i)) 0 with hneg | he | hpos
    · filter_upwards [hc.eventually_lt continuousAt_const hneg] with y hy _
      exact ⟨iff_of_false hy.ne hneg.ne, iff_of_true hy.le hneg.le⟩
    · refine Eventually.of_forall fun y hy ↦ ?_
      have hy0 : eval y (f i) = 0 :=
        RingHom.mem_ker.1 (hy (mem_of_eval_eq_zero f hzK hx hp hz he))
      exact ⟨iff_of_true hy0 he, iff_of_true hy0.le he.le⟩
    · filter_upwards [continuousAt_const.eventually_lt hc hpos] with y hy _
      exact ⟨iff_of_false hy.ne' hpos.ne', iff_of_false hy.not_ge hpos.not_ge⟩
  exact (eventually_all.2 h).mono fun y hy hyP i ↦ hy i hyP

/-- A property that holds near every lift in the zero loci of the primes of level `n` holds near the
point in the layer. -/
private theorem eventually_layer [Finite ι] [T2Space Y] (hK : IsCompact K) (hq : Continuous q)
    {n : ℕ} {x : Y} {A : Y → Prop}
    (h : ∀ P ∈ cutPrimes f n, ∀ z ∈ K ∩ zeroLocus P, q z = x →
      ∀ᶠ y in 𝓝 z, y ∈ K ∩ zeroLocus P → A (q y)) :
    ∀ᶠ y in 𝓝[layer f K q n] x, A y := by
  let O (P : Ideal (MvPolynomial (Fin d) ℝ)) : Set (Fin d → ℝ) :=
    interior {y | y ∈ K ∩ zeroLocus P → A (q y)}
  let B (P : Ideal (MvPolynomial (Fin d) ℝ)) : Set Y := q '' ((K ∩ zeroLocus P) \ O P)
  have hB (P) : IsClosed (B P) := (((hK.inter_right (isClosed_zeroLocus P)).diff
    isOpen_interior).image hq).isClosed
  have hev : ∀ᶠ y in 𝓝 x, ∀ P ∈ cutPrimes f n, y ∉ B P := by
    refine (eventually_all_finite (finite_cutPrimes f n)).2 fun P hP ↦ ?_
    refine (hB P).isOpen_compl.eventually_mem ?_
    rintro ⟨z, ⟨hz, hzO⟩, hzx⟩
    exact hzO (mem_interior_iff_mem_nhds.2 (h P hP z hz hzx))
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds hev, eventually_mem_nhdsWithin]
    with y hy hyL
  obtain ⟨P, hP, z, hz, rfl⟩ := mem_iUnion₂.1 hyL
  by_contra hA
  exact hy P hP ⟨z, ⟨hz, fun hzO ↦ hA (interior_subset hzO hz)⟩, rfl⟩

end PolynomialStrata

open PolynomialStrata in
/-- Let `q` map a compact subset `K` of `ℝ^d` onto a Hausdorff space `Y`, and let `s : Y → ℝ^d` be
a function such that `s ∘ q` is given on `K` by one of finitely many polynomial maps `g k` that
depends only on the signs of finitely many polynomials `f i`. Then `Y` is the disjoint union of
`d + 1` locally closed sets on which `s` is continuous and the signs of given polynomials `h i` at
the points `s y` are locally constant. -/
theorem exists_strata_of_section {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {K : Set (Fin d → ℝ)} (hK : IsCompact K) {q : (Fin d → ℝ) → Y} (hq : Continuous q)
    (hcover : ∀ y, ∃ z ∈ K, q z = y) (s : Y → Fin d → ℝ) {κ ι τ : Type*} [Finite κ] [Finite ι]
    [Finite τ] (g : κ → Fin d → MvPolynomial (Fin d) ℝ) (f : ι → MvPolynomial (Fin d) ℝ)
    (hs : ∀ z ∈ K, ∃ k, ∀ y ∈ K, SameSigns f y z → s (q y) = fun i ↦ eval y (g k i))
    (h : τ → MvPolynomial (Fin d) ℝ) :
    ∃ S : Fin (d + 1) → Set Y, IsPartition S ∧ (∀ j, IsLocallyClosed (S j)) ∧
      (∀ j, ContinuousOn s (S j)) ∧
      ∀ j, ∀ x ∈ S j, ∀ᶠ y in 𝓝[S j] x, SameSigns h (s y) (s x) := by
  let F : ι ⊕ (κ × τ) → MvPolynomial (Fin d) ℝ := Sum.elim f fun z ↦ bind₁ (g z.1) (h z.2)
  have hF (y : Fin d → ℝ) (k : κ) (i : τ) :
      eval y (F (.inr (k, i))) = eval (fun j ↦ eval y (g k j)) (h i) := by
    simp only [F, Sum.elim_inr, ← coe_aeval_eq_eval, aeval_bind₁, RingHom.coe_coe]
  have key (j : ℕ) (x : Y) (hx : x ∉ layer F K q (j + 1)) (U : Set (Fin d → ℝ))
      (hU : U ∈ 𝓝 (s x)) :
      ∀ᶠ y in 𝓝[layer F K q j] x, s y ∈ U ∧ SameSigns h (s y) (s x) := by
    refine eventually_layer F hK hq fun P hP z hz hzx ↦ ?_
    subst hzx
    obtain ⟨k, hk⟩ := hs z hz.1
    have hz' := hk z hz.1 fun i ↦ ⟨Iff.rfl, Iff.rfl⟩
    have hg : Continuous fun y ↦ fun i ↦ eval y (g k i) :=
      continuous_pi fun i ↦ continuous_eval _
    have hgU : ∀ᶠ y in 𝓝 z, (fun i ↦ eval y (g k i)) ∈ U := hg.continuousAt (by rwa [hz'] at hU)
    filter_upwards [hgU, eventually_sameSigns F hz.1 hx hP hz.2] with y hyU hy hyP
    have hsign := hy hyP.2
    have hsy := hk y hyP.1 fun i ↦ hsign (.inl i)
    refine ⟨by rwa [hsy], fun i ↦ ?_⟩
    have := hsign (.inr (k, i))
    rwa [hF, hF, ← hsy, ← hz'] at this
  refine ⟨fun j ↦ stratum F (K := K) (q := q) j, isPartition_stratum F hcover, fun j ↦ ?_,
    fun j x hx ↦ ?_, fun j x hx ↦ ?_⟩
  · exact (isClosed_layer F hK hq j).isLocallyClosed.inter
      (isClosed_layer F hK hq (j + 1)).isOpen_compl.isLocallyClosed
  · refine fun U hU ↦ ?_
    exact nhdsWithin_mono x sdiff_subset ((key j x hx.2 U hU).mono fun _ h ↦ h.1)
  · exact nhdsWithin_mono x sdiff_subset ((key j x hx.2 univ univ_mem).mono fun _ h ↦ h.2)

end GeodesicComplexity
