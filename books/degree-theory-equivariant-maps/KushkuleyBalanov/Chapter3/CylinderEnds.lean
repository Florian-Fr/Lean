module

public import KushkuleyBalanov.Chapter3.CylinderPosition
public import TopComb.Homotopy.Freudenthal.Product
import Mathlib.Topology.UrysohnsLemma

/-!
# Chapter 3. Changing the ends of an equivariant cylinder

Adjust the ends of a given model by corrections supported away from the
times of its prescribed zeros. On every vertical segment where the two ends were
already correct, the model remains unchanged. The time cutoff is chosen
before applying the radial retraction to the target ball.
-/

@[expose] public section

noncomputable section

open Filter Set Topology Metric unitInterval TopComb

namespace KushkuleyBalanov

variable {G : Type*} [Group G] {M V : Type} [TopologicalSpace M] [CompactSpace M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  (τ : G →* Equiv.Perm M) (ρ : G →* (V ≃L[ℝ] V)) (hρ : ∀ g v, ‖ρ g v‖ = ‖v‖)
  (B : C(M × I, V)) (hB : ∀ g x t, B (τ g x, t) = ρ g (B (x, t)))
  (hb : ∀ p, ‖B p‖ ≤ 1) {N : Set M} (hN : IsClosed N)
  (hz : ∀ x ∈ N, B (x, 0) ≠ 0 ∧ B (x, 1) ≠ 0)
  (φ ψ : C(M, V)) (hφ : ∀ g x, φ (τ g x) = ρ g (φ x)) (hψ : ∀ g x, ψ (τ g x) = ρ g (ψ x))
  (hbφ : ∀ x, ‖φ x‖ ≤ 1) (hbψ : ∀ x, ‖ψ x‖ ≤ 1)

include hρ hB hb hN hz hφ hψ hbφ hbψ in
/-- End corrections leave the germ of the model unchanged at every
zero over the given closed set.
No assumption on the orbit types is needed. -/
theorem exists_cylinder_end_adjustment :
    ∃ A : C(M × I, V), (∀ g x t, A (τ g x, t) = ρ g (A (x, t))) ∧
      (∀ p, ‖A p‖ ≤ 1) ∧ (∀ x, A (x, 0) = φ x) ∧ (∀ x, A (x, 1) = ψ x) ∧
      (∀ x, B (x, 0) = φ x → B (x, 1) = ψ x → ∀ t, A (x, t) = B (x, t)) ∧
      ∀ p, p.1 ∈ N → B p = 0 → A =ᶠ[𝓝 p] B := by
  let Z := Prod.snd '' (Prod.fst ⁻¹' N ∩ B ⁻¹' {0})
  have hc : IsClosed Z :=
    (((hN.preimage continuous_fst).inter (isClosed_singleton.preimage B.continuous)).isCompact.image
      continuous_snd).isClosed
  have hd : Disjoint Z ({0, 1} : Set I) := by
    rw [disjoint_left]
    rintro _ ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩ (he | he)
    · exact (hz x hx).1 (by change t = 0 at he; subst t; exact ht)
    · exact (hz x hx).2 (by change t = 1 at he; subst t; exact ht)
  obtain ⟨u, hu₀, hu₁, -⟩ := exists_continuous_zero_one_of_isClosed hc
    (isClosed_singleton.union isClosed_singleton) hd
  let r (t : I) := max 0 (u t + u t - 1)
  have hr : Continuous r :=
    continuous_const.max ((u.continuous.add u.continuous).sub continuous_const)
  let F (p : M × I) := B p +
    (r p.2 * (1 - p.2.val)) • (φ p.1 - B (p.1, 0)) +
    (r p.2 * p.2.val) • (ψ p.1 - B (p.1, 1))
  have hF : Continuous F := by unfold F; fun_prop
  let A : C(M × I, V) :=
    ⟨fun p => FrProd.ballRetract (F p), FrProd.continuous_ballRetract.comp hF⟩
  have ha (p : M × I) (v : V) (he : F p = v) (hv : ‖v‖ ≤ 1) : A p = v := by
    change FrProd.ballRetract (F p) = v
    rw [he]
    exact FrProd.ballRetract_of_mem (mem_closedBall_zero_iff.mpr hv)
  refine ⟨A, ?_, fun _ => mem_closedBall_zero_iff.mp (FrProd.ballRetract_mem _), ?_, ?_, ?_, ?_⟩
  · intro g x t
    have he : F (τ g x, t) = ρ g (F (x, t)) := by
      simp only [F, hB, hφ, hψ, map_smul, map_add, map_sub]
    change FrProd.ballRetract (F (τ g x, t)) = ρ g (FrProd.ballRetract (F (x, t)))
    rw [he, FrProd.ballRetract, FrProd.ballRetract, hρ, map_smul]
  · intro x
    have h : r 0 = 1 := by
      unfold r
      rw [hu₁ (show (0 : I) ∈ ({0} ∪ {1} : Set I) by simp)]
      norm_num
    exact ha _ _ (by simp [F, h]) (hbφ x)
  · intro x
    have h : r 1 = 1 := by
      unfold r
      rw [hu₁ (show (1 : I) ∈ ({0} ∪ {1} : Set I) by simp)]
      norm_num
    exact ha _ _ (by simp [F, h]) (hbψ x)
  · intro x h₀ h₁ t
    exact ha _ _ (by simp [F, h₀, h₁]) (hb _)
  · intro p hx hp
    have hp' : u p.2 = 0 := hu₀ (show p.2 ∈ Z from ⟨p, ⟨hx, hp⟩, rfl⟩)
    have hl : ∀ᶠ q : M × I in 𝓝 p, u q.2 + u q.2 < 1 :=
      (isOpen_lt ((u.continuous.add u.continuous).comp continuous_snd) continuous_const).mem_nhds
        (by change u p.2 + u p.2 < 1; simp [hp'])
    filter_upwards [hl] with q hq
    have h : r q.2 = 0 := max_eq_left (sub_nonpos.mpr hq.le)
    exact ha _ _ (by simp [F, h]) (hb _)

end KushkuleyBalanov
