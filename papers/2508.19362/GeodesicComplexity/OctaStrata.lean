module

public import GeodesicComplexity.Defs
public import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial

@[expose] public section

/-! # Five locally closed strata for polynomial sign tests

The four coordinates of a pair of folded points on the octahedron in Section 3.3 of
arXiv:2508.19362 admit a partition into five locally closed subsets on each of which any
prescribed finite collection of polynomial signs is locally constant. For a prime ideal
covering part of the current set, cut its real zero locus by each test polynomial outside
the ideal. These cuts are covered by finitely many primes of strictly greater height.
-/

noncomputable section

namespace GeodesicComplexity.Octahedron

open Set Filter Topology MvPolynomial

abbrev Poly4 := MvPolynomial (Fin 4) ℝ

variable {ι : Type*} [Finite ι] (f : ι → Poly4)

private def cutPrimes (f : ι → Poly4) : ℕ → Set (Ideal Poly4)
  | 0 => {⊥}
  | n + 1 => ⋃ P ∈ cutPrimes f n, ⋃ i : ι, ⋃ (_ : f i ∉ P), (P ⊔ Ideal.span {f i}).minimalPrimes

private theorem finite_primes (n : ℕ) : (cutPrimes f n).Finite := by
  induction n with
  | zero => exact finite_singleton _
  | succ n ih =>
    rw [cutPrimes]
    exact ih.biUnion fun P _ => finite_iUnion fun i => finite_iUnion fun _ =>
      Ideal.finite_minimalPrimes_of_isNoetherianRing _ _

omit [Finite ι] in
private theorem primes_height (n : ℕ) {P : Ideal Poly4} (h : P ∈ cutPrimes f n) :
    P.IsPrime ∧ n ≤ P.height := by
  induction n generalizing P with
  | zero =>
    change P ∈ ({⊥} : Set (Ideal Poly4)) at h
    rw [mem_singleton_iff] at h
    subst P
    exact ⟨inferInstance, by simp⟩
  | succ n ih =>
    rw [cutPrimes] at h
    simp only [mem_iUnion] at h
    obtain ⟨Q, hQ, i, hi, hP⟩ := h
    obtain ⟨hprime, hht⟩ := ih hQ
    have hp : P.IsPrime := hP.isPrime
    have hsub : Q < P := by
      refine lt_of_le_not_ge (le_sup_left.trans hP.le) fun he => hi ?_
      exact (Ideal.span_singleton_le_iff_mem _).mp (le_sup_right.trans (hP.le.trans he))
    refine ⟨hp, ?_⟩
    rw [Nat.cast_succ]
    exact (add_le_add hht le_rfl).trans (Ideal.height_add_one_le_of_lt_of_isPrime hsub)

omit [Finite ι] in
private theorem primes_empty : cutPrimes f 5 = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro P hP
  obtain ⟨hp, hht⟩ := primes_height f _ hP
  have hd := Ideal.height_le_ringKrullDim_of_isPrime (I := P)
  have hb := (WithBot.coe_le_coe.mpr hht).trans hd
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    zero_add, Nat.card_eq_fintype_card, Fintype.card_fin] at hb
  norm_cast at hb

private def zeroLocus (P : Ideal Poly4) : Set (Fin 4 → ℝ) :=
  {x | P ≤ RingHom.ker (eval x)}

private theorem zeroLocus_closed (P : Ideal Poly4) : IsClosed (zeroLocus P) := by
  have he : zeroLocus P = ⋂ p ∈ P, {x | eval x p = 0} := by
    ext x
    simp only [zeroLocus, mem_ofPred_eq, mem_iInter]
    exact ⟨fun h p hp => RingHom.mem_ker.mp (h hp),
      fun h p hp => RingHom.mem_ker.mpr (h p hp)⟩
  rw [he]
  exact isClosed_iInter fun p => isClosed_iInter fun _ =>
    isClosed_eq (continuous_eval p) continuous_const

private def layer (n : ℕ) : Set (Fin 4 → ℝ) := ⋃ P ∈ cutPrimes f n, zeroLocus P

private theorem layer_closed (n : ℕ) : IsClosed (layer f n) := by
  exact (finite_primes f n).isClosed_biUnion fun P _ => zeroLocus_closed P

omit [Finite ι] in
private theorem layer_antitone : Antitone (layer f) := by
  apply antitone_nat_of_succ_le
  intro n x hx
  simp only [layer, cutPrimes, mem_iUnion] at hx
  obtain ⟨P, ⟨Q, hQ, i, _, hP⟩, h⟩ := hx
  exact mem_biUnion hQ (show x ∈ zeroLocus Q from (le_sup_left.trans hP.le).trans h)

private def stratum (n : ℕ) : Set (Fin 4 → ℝ) := layer f n \ layer f (n + 1)

omit [Finite ι] in
private theorem partition_strata : IsPartition (fun j : Fin 5 => stratum f j) := by
  classical
  have hzero (x : Fin 4 → ℝ) : x ∈ layer f 0 :=
    mem_biUnion (show (⊥ : Ideal Poly4) ∈ cutPrimes f 0 by simp [cutPrimes])
      (show (⊥ : Ideal Poly4) ≤ RingHom.ker (eval x) from bot_le)
  have hlast : layer f 5 = ∅ := by simp [layer, primes_empty]
  refine ⟨?_, ?_⟩
  · intro j k h
    apply Set.disjoint_left.mpr
    intro x hx hy
    rcases lt_or_gt_of_ne h with hj | hk
    · exact hx.2 (layer_antitone f (show j.val + 1 ≤ k.val from hj) hy.1)
    · exact hy.2 (layer_antitone f (show k.val + 1 ≤ j.val from hk) hx.1)
  · apply Set.eq_univ_of_forall
    intro x
    have h : ∃ n, x ∉ layer f (n + 1) := ⟨4, by rw [show 4 + 1 = 5 by rfl, hlast]; simp⟩
    have hl : Nat.find h ≤ 4 := Nat.find_min' h (by rw [show 4 + 1 = 5 by rfl, hlast]; simp)
    refine mem_iUnion.mpr ⟨⟨Nat.find h, by omega⟩, ?_, Nat.find_spec h⟩
    change x ∈ layer f (Nat.find h)
    rcases Nat.eq_zero_or_pos (Nat.find h) with hn | hn
    · rw [hn]
      exact hzero x
    · have hmem := not_not.mp (Nat.find_min h (show Nat.find h - 1 < Nat.find h by omega))
      rwa [Nat.sub_add_cancel hn] at hmem

omit [Finite ι] in
private theorem test_mem {n : ℕ} {x : Fin 4 → ℝ} (hx : x ∈ stratum f n)
    {P : Ideal Poly4} (hp : P ∈ cutPrimes f n) (hz : x ∈ zeroLocus P)
    {i : ι} (hi : eval x (f i) = 0) : f i ∈ P := by
  by_contra h
  have hsub : P ⊔ Ideal.span {f i} ≤ RingHom.ker (eval x) :=
    sup_le hz ((Ideal.span_singleton_le_iff_mem _).mpr (RingHom.mem_ker.mpr hi))
  have : (RingHom.ker (eval x)).IsPrime := RingHom.ker_isPrime _
  obtain ⟨Q, hQ, he⟩ := Ideal.exists_minimalPrimes_le hsub
  apply hx.2
  simp only [layer, cutPrimes, mem_iUnion]
  exact ⟨Q, ⟨P, hp, i, h, hQ⟩, he⟩

private theorem zero_near {n : ℕ} {x : Fin 4 → ℝ} (hx : x ∈ stratum f n)
    {i : ι} (hi : eval x (f i) = 0) :
    ∀ᶠ y in 𝓝[stratum f n] x, eval y (f i) = 0 := by
  have hg : ∀ᶠ y in 𝓝 x, ∀ P ∈ cutPrimes f n, y ∈ zeroLocus P → x ∈ zeroLocus P := by
    refine (eventually_all_finite (finite_primes f n)).mpr ?_
    intro P _
    by_cases h : x ∈ zeroLocus P
    · exact Eventually.of_forall fun _ _ => h
    · filter_upwards [(zeroLocus_closed P).isOpen_compl.eventually_mem h] with y hy
      exact fun h' => (hy h').elim
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds hg, eventually_mem_nhdsWithin]
    with y hy hys
  obtain ⟨P, hp, hz⟩ := mem_iUnion₂.mp hys.1
  exact RingHom.mem_ker.mp (hz (test_mem f hx hp (hy P hp hz) hi))

/-- Five locally closed sets suffice for simultaneous local sign tests in the four folded
coordinates of Section 3.3 of arXiv:2508.19362. -/
theorem exists_sign_strata {ι : Type*} [Finite ι] (f : ι → MvPolynomial (Fin 4) ℝ) :
    ∃ S : Fin 5 → Set (Fin 4 → ℝ), IsPartition S ∧ (∀ j, IsLocallyClosed (S j)) ∧
      ∀ j, ∀ x ∈ S j, ∀ᶠ y in 𝓝[S j] x, ∀ i,
        (eval y (f i) = 0 ↔ eval x (f i) = 0) ∧ (eval y (f i) ≤ 0 ↔ eval x (f i) ≤ 0) := by
  refine ⟨fun j => stratum f j, partition_strata f, ?_, ?_⟩
  · exact fun j => (layer_closed f j).isLocallyClosed.inter
      (layer_closed f (j + 1)).isOpen_compl.isLocallyClosed
  intro j x hx
  apply eventually_all.mpr
  intro i
  have h := (continuous_eval (f i)).continuousAt (x := x)
  rcases lt_trichotomy (eval x (f i)) 0 with hneg | he | hpos
  · filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (h.eventually_lt continuousAt_const hneg)] with y hy
    exact ⟨iff_of_false hy.ne hneg.ne, iff_of_true hy.le hneg.le⟩
  · filter_upwards [zero_near f hx he] with y hy
    exact ⟨iff_of_true hy he, iff_of_true hy.le he.le⟩
  · filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (continuousAt_const.eventually_lt h hpos)] with y hy
    exact ⟨iff_of_false hy.ne' hpos.ne', iff_of_false hy.not_ge hpos.not_ge⟩

end GeodesicComplexity.Octahedron
