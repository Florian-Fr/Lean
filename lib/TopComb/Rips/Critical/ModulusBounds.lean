module

public import TopComb.Rips.Critical.Modulus
public import TopComb.Rips.Critical.Nets
public import TopComb.Rips.Critical.GeoSphere
public import TopComb.Index.Connectivity

@[expose] public section

/-! # Generalized Dubins–Schwarz lower bounds -/

noncomputable section
namespace TopComb.Rips
open TopComb TopComb.Examples Metric
open scoped ENNReal

/-- Theorem 1.3 of arXiv:2301.00246. An odd function to the geodesic sphere has modulus at least
the critical
Vietoris–Rips coindex scale. No continuity of the function is assumed. -/
theorem cnk_le_modDisc {n k : ℕ} (f : GeoSphere k → GeoSphere n) (hf : ∀ x, f (-x) = -f x) :
    ENNReal.ofReal (cnk n k) ≤ modDisc f := by
  by_contra! small
  obtain ⟨b,hb,hc⟩ := exists_between small
  have fin : b ≠ ⊤ := (hc.trans_le le_top).ne
  obtain ⟨α, hα, localBound⟩ := exists_scale_of_modDisc_lt f hb
  let F (x : Rips.S k) := (f (GeoSphere.ofSphere x)).toSphere
  have odd (x : Rips.S k) : F (-x) = -F x := by simp [F,hf]
  have cr : cnk n k ≤ b.toReal := by
    apply cnk_le_of_local F odd hα ENNReal.toReal_nonneg
    intro x y hxy
    have hh := localBound (GeoSphere.ofSphere x) (GeoSphere.ofSphere y) hxy
    have hr := ENNReal.toReal_mono fin hh.le
    rw [edist_dist, ENNReal.toReal_ofReal dist_nonneg] at hr
    exact hr
  exact hc.not_ge ((ENNReal.ofReal_le_ofReal cr).trans_eq (ENNReal.ofReal_toReal fin))

/-- Theorem 7.9 of arXiv:2301.00246 for equivariant domains of coindex at least `k`. -/
theorem cnk_le_modDisc_of_coindex {n k : ℕ} {X : Type*} [TopologicalSpace X] {τ : X → X}
    (hX : CoindexGE τ k) (f : X → GeoSphere n) (hf : ∀ x, f (τ x) = -f x) :
    ENNReal.ofReal (cnk n k) ≤ modDisc f := by
  obtain ⟨g,hg⟩ := hX
  let u : GeoSphere k → X := fun x => g x.toSphere
  have odd (x : GeoSphere k) : (f ∘ u) (-x) = -(f ∘ u) x := by simp [u,hg,hf]
  exact (cnk_le_modDisc (f ∘ u) odd).trans (modDisc_comp_le f u (g.continuous.comp (GeoSphere.homeomorph k).continuous))

/-- The connected-space consequence of Theorem 7.9 of arXiv:2301.00246. -/
theorem cnk_le_modDisc_of_connected {n k : ℕ} {X : Type*} [TopologicalSpace X] {τ : C(X,X)}
    (hτ : Function.Involutive τ) (conn : ConnectedCover.ConnectedBelow X k)
    (f : X → GeoSphere n) (hf : ∀ x, f (τ x) = -f x) : ENNReal.ofReal (cnk n k) ≤ modDisc f :=
  cnk_le_modDisc_of_coindex (ConnectedCover.coindex hτ conn) f hf

end TopComb.Rips
