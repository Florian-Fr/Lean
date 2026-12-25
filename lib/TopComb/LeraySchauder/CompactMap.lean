module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.Complex.Tietze
import TauCeti.Analysis.Convex.PartitionOfUnity

/-!
# Compact maps and compact vector fields

A map `A` is compact on a set `s` if it is continuous on `s` and takes `s` into a compact set
(`TopComb.LeraySchauder.IsCompactMapOn`). A map `Φ` of a normed space is a compact vector field on
`s` if `x ↦ x - Φ x` is compact on `s` (`TopComb.LeraySchauder.IsCompactField`).

* `exists_finiteDimensional_approx`: a compact map can be approximated uniformly by a continuous
  map into a finite-dimensional subspace (Schauder projection).
* `exists_pos_forall_le_norm_sub`: a family `x - A (t, x)` given by a compact map on the product
  of a compact set of parameters and a closed set is bounded away from zero if it has no zeros.

The source is M. A. Krasnosel'skiĭ and P. P. Zabreĭko, *Geometrical methods of nonlinear
analysis* (1984), Chapter 2.
-/

@[expose] public section

noncomputable section

open Set Metric Filter Topology Module

namespace TopComb.LeraySchauder

variable {X Y E F : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- A map is compact on `s` if it is continuous on `s` and maps `s` into a compact set. -/
structure IsCompactMapOn (A : X → E) (s : Set X) : Prop where
  /-- The map is continuous on the set. -/
  continuousOn : ContinuousOn A s
  /-- The values lie in a compact set. -/
  exists_compact : ∃ K, IsCompact K ∧ MapsTo A s K

/-- `Φ` is a compact vector field on `s` if `Φ = 1 - A` for a compact map `A` on `s`. -/
def IsCompactField (Φ : E → E) (s : Set E) : Prop := IsCompactMapOn (fun x => x - Φ x) s

namespace IsCompactMapOn

variable {A B : X → E} {s t : Set X}

theorem mono (h : IsCompactMapOn A t) (hst : s ⊆ t) : IsCompactMapOn A s :=
  ⟨h.1.mono hst, let ⟨K, hK, hm⟩ := h.2; ⟨K, hK, hm.mono_left hst⟩⟩

theorem congr (h : IsCompactMapOn A s) (hAB : EqOn B A s) : IsCompactMapOn B s :=
  ⟨h.1.congr hAB, let ⟨K, hK, hm⟩ := h.2; ⟨K, hK, hm.congr hAB.symm⟩⟩

theorem const (c : E) : IsCompactMapOn (fun _ : X => c) s :=
  ⟨continuousOn_const, {c}, isCompact_singleton, fun _ _ => rfl⟩

/-- Composition with a continuous map on the left. -/
theorem continuous_comp {g : E → F} (hg : Continuous g) (h : IsCompactMapOn A s) :
    IsCompactMapOn (fun x => g (A x)) s :=
  ⟨hg.comp_continuousOn h.1, let ⟨K, hK, hm⟩ := h.2
    ⟨g '' K, hK.image hg, fun _ hx => mem_image_of_mem g (hm hx)⟩⟩

/-- Composition with a continuous map on the right. -/
theorem comp (h : IsCompactMapOn A s) {f : Y → X} {u : Set Y} (hf : ContinuousOn f u)
    (hu : MapsTo f u s) : IsCompactMapOn (fun y => A (f y)) u :=
  ⟨h.1.comp hf hu, let ⟨K, hK, hm⟩ := h.2; ⟨K, hK, fun _ hy => hm (hu hy)⟩⟩

theorem prodMk {B : X → F} (hA : IsCompactMapOn A s) (hB : IsCompactMapOn B s) :
    IsCompactMapOn (fun x => (A x, B x)) s := by
  obtain ⟨K, hK, hm⟩ := hA.2
  obtain ⟨L, hL, hn⟩ := hB.2
  exact ⟨hA.1.prodMk hB.1, K ×ˢ L, hK.prod hL, fun x hx => ⟨hm hx, hn hx⟩⟩

theorem add (hA : IsCompactMapOn A s) (hB : IsCompactMapOn B s) :
    IsCompactMapOn (fun x => A x + B x) s :=
  (hA.prodMk hB).continuous_comp (g := fun p : E × E => p.1 + p.2) (by fun_prop)

theorem sub (hA : IsCompactMapOn A s) (hB : IsCompactMapOn B s) :
    IsCompactMapOn (fun x => A x - B x) s :=
  (hA.prodMk hB).continuous_comp (g := fun p : E × E => p.1 - p.2) (by fun_prop)

theorem neg (hA : IsCompactMapOn A s) : IsCompactMapOn (fun x => -A x) s :=
  hA.continuous_comp continuous_neg

/-- Multiplication by a bounded continuous function. -/
theorem smul [NormedSpace ℝ E] {a : X → ℝ} (ha : IsCompactMapOn a s) (hA : IsCompactMapOn A s) :
    IsCompactMapOn (fun x => a x • A x) s :=
  (ha.prodMk hA).continuous_comp (g := fun p : ℝ × E => p.1 • p.2) (by fun_prop)

/-- A continuous map on a compact set is compact. -/
theorem of_isCompact (hs : IsCompact s) (hA : ContinuousOn A s) : IsCompactMapOn A s :=
  ⟨hA, A '' s, hs.image_of_continuousOn hA, mapsTo_image A s⟩

theorem isCompact_closure_image (hA : IsCompactMapOn A s) : IsCompact (closure (A '' s)) := by
  obtain ⟨K, hK, hm⟩ := hA.2
  exact hK.closure_of_subset hm.image_subset

/-- A map is compact on `s` if and only if it is continuous on `s` and the image has compact
closure. -/
theorem _root_.TopComb.LeraySchauder.isCompactMapOn_iff :
    IsCompactMapOn A s ↔ ContinuousOn A s ∧ IsCompact (closure (A '' s)) :=
  ⟨fun h => ⟨h.1, h.isCompact_closure_image⟩, fun h =>
    ⟨h.1, _, h.2, fun _ hx => subset_closure (mem_image_of_mem A hx)⟩⟩

end IsCompactMapOn

namespace IsCompactField

variable {Φ Ψ : E → E} {s t : Set E}

theorem mono (h : IsCompactField Φ t) (hst : s ⊆ t) : IsCompactField Φ s :=
  IsCompactMapOn.mono h hst

theorem congr (h : IsCompactField Φ s) (hΦ : EqOn Ψ Φ s) : IsCompactField Ψ s :=
  IsCompactMapOn.congr h fun x hx => by simp only [hΦ hx]

theorem continuousOn (h : IsCompactField Φ s) : ContinuousOn Φ s :=
  (continuousOn_id.sub (IsCompactMapOn.continuousOn h)).congr fun x _ => by simp

theorem id : IsCompactField (fun x : E => x) s :=
  (IsCompactMapOn.const (0 : E)).congr fun x _ => by simp

theorem sub_const (h : IsCompactField Φ s) (p : E) : IsCompactField (fun x => Φ x - p) s :=
  (IsCompactMapOn.add h (.const p)).congr fun x _ => by simp only; abel

/-- In a finite-dimensional space every continuous map on a bounded closed set is a compact
vector field. -/
theorem of_finiteDimensional [NormedSpace ℝ E] [FiniteDimensional ℝ E] (hb : Bornology.IsBounded s)
    (hs : IsClosed s) (hΦ : ContinuousOn Φ s) : IsCompactField Φ s :=
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  .of_isCompact (isCompact_of_isClosed_isBounded hs hb) (continuousOn_id.sub hΦ)

end IsCompactField

/-- Let `A` be compact on `C × s` with `C` compact and `s` closed. If no `x ∈ s` is a fixed point
of `A (t, ·)` for `t ∈ C`, then `x - A (t, x)` is bounded away from zero. -/
theorem exists_pos_forall_le_norm_sub {T : Type*} [PseudoMetricSpace T] {A : T × E → E}
    {C : Set T} {s : Set E} (hC : IsCompact C) (hs : IsClosed s)
    (hA : IsCompactMapOn A (C ×ˢ s)) (h0 : ∀ t ∈ C, ∀ x ∈ s, x ≠ A (t, x)) :
    ∃ m > 0, ∀ t ∈ C, ∀ x ∈ s, m ≤ ‖x - A (t, x)‖ := by
  by_contra! h
  obtain ⟨K, hK, hm⟩ := hA.2
  choose t ht x hx hlt using fun n : ℕ => h (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  obtain ⟨⟨a, y⟩, hay, φ, hφ, hlim⟩ := (hC.prod hK).tendsto_subseq
    (x := fun n => (t n, A (t n, x n))) fun n => ⟨ht n, hm ⟨ht n, hx n⟩⟩
  have h1 : Tendsto (fun n => t (φ n)) atTop (𝓝 a) := (continuous_fst.tendsto _).comp hlim
  have h2 : Tendsto (fun n => A (t (φ n), x (φ n))) atTop (𝓝 y) :=
    (continuous_snd.tendsto _).comp hlim
  have h3 : Tendsto (fun n => x n - A (t n, x n)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => (hlt n).le) tendsto_one_div_add_atTop_nhds_zero_nat
  have h4 : Tendsto (fun n => x (φ n)) atTop (𝓝 y) := by
    simpa using (h3.comp hφ.tendsto_atTop).add h2
  have hy : y ∈ s := hs.mem_of_tendsto h4 (Eventually.of_forall fun n => hx _)
  have h5 : Tendsto (fun n => A (t (φ n), x (φ n))) atTop (𝓝 (A (a, y))) :=
    (hA.1 (a, y) ⟨hay.1, hy⟩).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨h1.prodMk_nhds h4, Eventually.of_forall fun n => ⟨ht _, hx _⟩⟩)
  exact h0 a hay.1 y hy (tendsto_nhds_unique h2 h5)

/-- A compact vector field without zeros on a closed set is bounded away from zero. -/
theorem IsCompactField.exists_pos_forall_le_norm {Φ : E → E} {s : Set E} (hs : IsClosed s)
    (hΦ : IsCompactField Φ s) (h0 : ∀ x ∈ s, Φ x ≠ 0) : ∃ m > 0, ∀ x ∈ s, m ≤ ‖Φ x‖ := by
  obtain ⟨m, hm, h⟩ := exists_pos_forall_le_norm_sub (T := ℝ) (A := fun p => p.2 - Φ p.2)
    (isCompact_singleton (x := 0)) hs
    (IsCompactMapOn.comp (f := Prod.snd) hΦ continuousOn_snd fun p hp => hp.2)
    fun t _ x hx h => h0 x hx (by simpa using sub_eq_zero.2 h)
  exact ⟨m, hm, fun x hx => by simpa using h 0 rfl x hx⟩

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

/-- **Schauder projection.** On a compact set the identity can be approximated uniformly by a
continuous map into a finite-dimensional subspace. -/
theorem exists_schauderProjection {K : Set E} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Q : Submodule ℝ E) (_ : FiniteDimensional ℝ Q) (P : E → Q), ContinuousOn P K ∧
      ∀ y ∈ K, ‖(P y : E) - y‖ ≤ ε := by
  classical
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  obtain ⟨s, ρ, hρ⟩ := ContinuousMap.exists_partitionOfUnity_dist_finsum_smul_le
    ⟨((↑) : K → E), continuous_subtype_val⟩ hε
  let T : Set E := (↑) '' (s : Set K)
  have hT : T.Finite := s.finite_toSet.image _
  have : FiniteDimensional ℝ (Submodule.span ℝ T) := FiniteDimensional.span_of_finite ℝ hT
  let v : s → Submodule.span ℝ T := fun k => ⟨k, Submodule.subset_span ⟨k, k.2, rfl⟩⟩
  let P : K → Submodule.span ℝ T := fun y => ∑ k, ρ k y • v k
  have hP : Continuous P := by fun_prop
  refine ⟨Submodule.span ℝ T, this, fun y => if hy : y ∈ K then P ⟨y, hy⟩ else 0, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    convert hP using 1
    funext y; simp [domRestrict]
  · intro y hy
    have h := hρ ⟨y, hy⟩
    rw [finsum_eq_sum_of_fintype, dist_eq_norm] at h
    simpa [hy, P, v] using h

/-- **Finite-dimensional approximation.** A compact map can be approximated uniformly by a
continuous map into a finite-dimensional subspace containing a given one. -/
theorem exists_finiteDimensional_approx {A : X → E} {s : Set X} (hA : IsCompactMapOn A s)
    (Q₀ : Submodule ℝ E) [FiniteDimensional ℝ Q₀] {ε : ℝ} (hε : 0 < ε) :
    ∃ (Q : Submodule ℝ E) (_ : FiniteDimensional ℝ Q) (G : X → Q), Q₀ ≤ Q ∧ ContinuousOn G s ∧
      ∀ x ∈ s, ‖(G x : E) - A x‖ < ε := by
  obtain ⟨K, hK, hm⟩ := hA.2
  obtain ⟨Q, hQ, P, hP, hPK⟩ := exists_schauderProjection hK (half_pos hε)
  refine ⟨Q₀ ⊔ Q, inferInstance, fun x => Submodule.inclusion le_sup_right (P (A x)),
    le_sup_left, ?_, fun x hx => (hPK _ (hm hx)).trans_lt (half_lt_self hε)⟩
  exact (Submodule.inclusion (le_sup_right : Q ≤ Q₀ ⊔ Q)).continuous_of_finiteDimensional
    |>.comp_continuousOn (hP.comp hA.1 hm)

/-- A continuous map from a closed subset of a normal space to a finite-dimensional space extends
continuously. -/
theorem exists_continuous_eqOn [NormalSpace X] [FiniteDimensional ℝ F] {s : Set X}
    (hs : IsClosed s) {G : X → F} (hG : ContinuousOn G s) : ∃ G' : C(X, F), EqOn G' G s := by
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq hs ⟨s.domRestrict G, hG.domRestrict⟩
  exact ⟨g, fun x hx => congrArg (· ⟨x, hx⟩) hg⟩

end TopComb.LeraySchauder
