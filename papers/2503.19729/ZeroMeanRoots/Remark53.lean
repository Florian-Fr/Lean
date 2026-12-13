module

public import ZeroMeanRoots.Multivariate
public import TopComb.OddMaps.RipsUpper
public import PaperLib.AlgebraicTopology.SimplicialComplex.FreeQuotientCovering

@[expose] public section

/-!
# Remark 5.3: the Čech complex of balls of the torus

The nerve (Čech complex) of the closed balls of radius `r ≥ 0` of `(S¹)^n` (`cechTorus n hr`) has
the points of the torus as vertices (the centers of the balls); a nonempty finite set of centers is
a face when the balls around them have a common point. Its realization carries the weak topology.

Remark 5.3, first part (`remark_5_3`): if the realization is `c`-connected, then every
multivariate trigonometric polynomial whose spectrum `S ⊆ ℕ^n ∖ {0}` has at most `(c + 1)/2`
elements has a zero on every closed ball of radius `r`. The proof is that of Theorem 1.2 with the
nerve in place of the simplex on the grid. Choose a prime `p` larger than every coordinate of
every `α ∈ S`, so that every `α ∈ S` has a coordinate not divisible by `p`. The group `(ℤ/p)^n`
acts on the nerve by translating the centers; the affine extension
`Σ λ_c c ↦ Σ λ_c γ(c)` of `γ = (e^{2πi⟨α, ·⟩})_{α ∈ S}` is equivariant, and it has a zero by
Volovikov's theorem. The centers in the support of the zero have balls with a common point `x`,
so they lie in the closed ball `B(x, r)`, on which every trigonometric polynomial with spectrum in
`S` changes sign and hence vanishes. Translations move this ball to any other center.
-/

noncomputable section

namespace ZeroMeanRoots

open Metric Module TopComb AbstractSimplicialComplex

variable {n : ℕ}

/-- The nerve (Čech complex) of the closed balls of radius `r ≥ 0` in `(S¹)^n`: the vertices are
the centers, and a nonempty finite set `σ` of centers is a face when `⋂_{c ∈ σ} B(c, r) ≠ ∅`. -/
def cechTorus (n : ℕ) {r : ℝ} (hr : 0 ≤ r) : AbstractSimplicialComplex (Torus n) where
  faces := {σ ∈ {σ : Finset (Torus n) | (⋂ c ∈ σ, closedBall c r).Nonempty} | σ.Nonempty}
  isRelLowerSet_faces := IsLowerSet.isRelLowerSet_sep _ fun σ τ hτσ ⟨y, hy⟩ => ⟨y, by
    simp only [Set.mem_iInter] at hy ⊢
    exact fun c hc => hy c (hτσ hc)⟩
  singleton_mem v := ⟨⟨v, by simpa using hr⟩, Finset.singleton_nonempty v⟩

theorem mem_cechTorus {r : ℝ} (hr : 0 ≤ r) {σ : Finset (Torus n)} :
    σ ∈ cechTorus n hr ↔ (⋂ c ∈ σ, closedBall c r).Nonempty ∧ σ.Nonempty := by
  rfl

/-- A prime larger than every coordinate of every element of `S`. -/
private theorem exists_prime_not_dvd (S : Finset (Fin n → ℕ)) (hS0 : 0 ∉ S) :
    ∃ p, p.Prime ∧ ∀ α ∈ S, ∃ i, ¬ p ∣ α i := by
  obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (∑ α ∈ S, ∑ i, α i + 1)
  refine ⟨p, hpp, fun α hα => ?_⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (ne_of_mem_of_not_mem hα hS0)
  refine ⟨i, fun hdvd => hi (Nat.eq_zero_of_dvd_of_lt hdvd ?_)⟩
  have h1 : α i ≤ ∑ j, α j := Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  have h2 : ∑ j, α j ≤ ∑ β ∈ S, ∑ j, β j :=
    Finset.single_le_sum (f := fun β : Fin n → ℕ => ∑ j, β j) (fun _ _ => Nat.zero_le _) hα
  omega

/-- **Remark 5.3** of arXiv:2503.19729, first part. Let `Σ` be the nerve (Čech complex) of the
closed balls of radius `r` in `(S¹)^n`. If `Σ` is `c`-connected, then every multivariate
trigonometric polynomial with spectrum `S ⊆ ℕ^n ∖ {0}` of size at most `(c + 1)/2` has a zero on
every closed ball of radius `r`. -/
theorem remark_5_3 {c : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (hconn : TopologicalSpace.IsNConnected c (cechTorus n hr).Realization)
    (S : Finset (Fin n → ℕ)) (hS0 : 0 ∉ S) (hcard : (S.card : ℝ) ≤ (c + 1) / 2)
    {f : Torus n → ℝ} (hf : IsMultiTrigPoly S f) (x : Torus n) :
    ∃ t ∈ closedBall x r, f t = 0 := by
  classical
  obtain ⟨p, hp, hdiv⟩ := exists_prime_not_dvd S hS0
  have : Fact p.Prime := ⟨hp⟩
  let K := cechTorus n hr
  -- `(ℤ/p)^n` acts on the vertices by translation, simplicially
  let _ : MulAction (GridGroup n p) (Torus n) :=
    { smul := fun g t => translate g.toAdd t
      one_smul := fun t => translate_zero t
      mul_smul := fun g h t => translate_add g.toAdd h.toAdd t }
  have hsmulv : ∀ (g : GridGroup n p) (t : Torus n), g • t = t + gridPt n p g.toAdd :=
    fun _ _ => rfl
  have : K.IsSimplicialAction (GridGroup n p) := ⟨fun g σ hσ => by
    obtain ⟨⟨y, hy⟩, hne⟩ := (mem_cechTorus hr).1 hσ
    refine (mem_cechTorus hr).2 ⟨⟨y + gridPt n p g.toAdd, ?_⟩, hne.map⟩
    simp only [Set.mem_iInter, Finset.mem_map, Function.Embedding.coeFn_mk] at hy ⊢
    rintro _ ⟨v, hv, rfl⟩
    have := hy v hv
    rw [mem_closedBall] at this ⊢
    rwa [hsmulv, dist_add_right]⟩
  let _ : MulAction (GridGroup n p) K.Realization := K.realizationMulAction (GridGroup n p)
  have : ContinuousConstSMul (GridGroup n p) K.Realization :=
    K.continuousConstSMul_realization (GridGroup n p)
  -- the equivariant test map `Σ λ_v v ↦ Σ λ_v γ(v)`
  let Φ := OddMaps.affineExtension K (trigMap S)
  have hΦe : ∀ (g : GridGroup n p) (y : K.Realization), Φ (g • y) = trigRep S p g (Φ y) := by
    intro g y
    simp only [Φ, OddMaps.affineExtension_apply]
    rw [realizationMulAction_smul_val K g y, Finsupp.sum_mapDomain_index, map_finsuppSum]
    · refine Finsupp.sum_congr fun v _ => ?_
      rw [map_smul, hsmulv, trigMap_add, trigRep_apply]
    · exact fun _ => zero_smul ℝ _
    · exact fun _ _ _ => add_smul _ _ _
  have hW : finrank ℝ (S → ℂ) - 1 ≤ c := by
    rw [finrank_trig]
    have : (2 * S.card : ℝ) ≤ c + 1 := by linarith
    have : 2 * S.card ≤ c + 1 := by exact_mod_cast this
    omega
  obtain ⟨y, hy⟩ := exists_eq_zero_of_representation mul_comm gridGroup_pow_eq_one (trigRep S p)
    (trigRep_fix S hdiv) (hconn.mono hW) Φ.continuous hΦe
  -- the centers in the support of the zero lie in one ball `B(x₀, r)`
  obtain ⟨⟨x₀, hx₀⟩, -⟩ := (mem_cechTorus hr).1 (support_mem K y)
  simp only [Set.mem_iInter] at hx₀
  obtain ⟨ℓ, hℓ⟩ := exists_linearMap_eq_trigMap hf
  obtain ⟨t, ht, ht0⟩ := exists_eq_zero_of_sum_smul_eq_zero (ℓ ∘ₗ trigRot S (x - x₀)) (trigMap S)
    (s := y.1.support) (w := y.1) (x := id) (fun v _ => Realization.nonneg K y v)
    (Realization.sum_eq_one K y) hy (isPreconnected_closedBall_torus x₀ r)
    (fun v hv _ => by simpa [mem_closedBall, dist_comm] using hx₀ v hv)
    ((LinearMap.continuous_of_finiteDimensional _).comp (continuous_trigMap S)).continuousOn
  -- translate the ball to the center `x`
  refine ⟨t + (x - x₀), ?_, ?_⟩
  · have h := dist_add_right t x₀ (x - x₀)
    rw [add_sub_cancel] at h
    rw [mem_closedBall, h]
    exact ht
  · rw [hℓ, trigMap_add]
    exact ht0

end ZeroMeanRoots
