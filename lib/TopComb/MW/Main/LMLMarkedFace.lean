module

public import TopComb.Unknot.Annulus
public import TopComb.PLMfd.NbhdCompareFix

@[expose] public section

/-!
# Moving marked boundary faces away from a protected subpolyhedron

If two full-dimensional faces of a boundary sphere contain the same interior
point, sufficiently small central subballs are carried onto each other by an
ambient PL homeomorphism fixing any protected subpolyhedron disjoint from
both faces.
-/

noncomputable section

open Set Metric TauCeti Topology Filter

namespace TopComb.MW.LML.MarkedFace

open UKCollar

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The concentric subball of a chosen cross-polytope chart. -/
def centralBall {n : ℕ} {B : Set E} (e : PLEquiv (crossBall n) B) (r : ℝ) : Set E :=
  {x | ∃ y : crossBall n, l1Norm (y : Fin n → ℝ) ≤ r ∧ (e.toHomeomorph y : E) = x}

omit [FiniteDimensional ℝ E] in
private theorem centralBall_eq_gauge {n : ℕ} {B S : Set E} (e : PLEquiv (crossBall n) B)
    (hBS : B ⊆ S) {ψ : E → ℝ}
    (hin : ∀ y (hy : y ∈ crossBall n), ψ (e.toHomeomorph ⟨y,hy⟩ : E) = l1Norm y)
    (hoff : ∀ y, y ∉ B → ψ y = 1) {r : ℝ} (hr : r < 1) :
    centralBall e r = {x ∈ S | ψ x ≤ r} := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨hBS (e.toHomeomorph y).2, (hin y y.2).symm ▸ hy⟩
  · rintro ⟨_,hψ⟩
    have hxB : x ∈ B := by
      by_contra hx
      exact hr.not_ge (hoff x hx ▸ hψ)
    let y := e.toHomeomorph.symm ⟨x,hxB⟩
    have he : (e.toHomeomorph y : E) = x := congrArg Subtype.val (e.toHomeomorph.apply_symm_apply _)
    refine ⟨y,?_,he⟩
    rw [← hin y y.2,he]
    exact hψ

/-- Match the central subballs of two full faces while fixing the protected
set pointwise. Both charts are centered at the same specified point. -/
theorem compare_centered_balls {m : ℕ} {S B B' K : Set E}
    (hS : IsPLSphere (m+1) S) (hB : IsPLBallE (m+1) B) (hB' : IsPLBallE (m+1) B')
    (hBS : B ⊆ S) (hB'S : B' ⊆ S) (hK : IsCompactPolyhedron K) (hKS : K ⊆ S)
    (hdis : Disjoint K (B ∪ B')) {p : E} (hp : p ∈ B \ plBoundary (m+1) B)
    (hp' : p ∈ B' \ plBoundary (m+1) B') :
    ∃ (e : PLEquiv (crossBall (m+1)) B) (f : PLEquiv (crossBall (m+1)) B'),
      (e.toHomeomorph ⟨0,zero_mem_crossBall' _⟩ : E) = p ∧
      (f.toHomeomorph ⟨0,zero_mem_crossBall' _⟩ : E) = p ∧
      ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ g : PLEquiv S S, g.MapsPair (centralBall e r) (centralBall f r) ∧
        ∀ x : S, x.val ∈ K → g.toHomeomorph x = x := by
  classical
  let e0 := (isPLBall_crossBall (m+1)).some.symm.trans hB.some
  let f0 := (isPLBall_crossBall (m+1)).some.symm.trans hB'.some
  obtain ⟨e,he⟩ := exists_chart_at (Nat.succ_pos m) e0 hp.1 hp.2
  obtain ⟨f,hf⟩ := exists_chart_at (Nat.succ_pos m) f0 hp'.1 hp'.2
  have hSc := hS.isPLManifold.1
  have hBC := (ballComplementStmt (m+1) E S B hS hB hBS).2.2
  have hB'C := (ballComplementStmt (m+1) E S B' hS hB' hB'S).2.2
  obtain ⟨ψ,hψ,hψ0,hψz,_,hψin,hψoff⟩ := exists_gauge hSc e hBS ((inter_comm _ _).trans hBC)
  obtain ⟨χ,hχ,hχ0,hχz,_,hχin,hχoff⟩ := exists_gauge hSc f hB'S ((inter_comm _ _).trans hB'C)
  refine ⟨e,f,he,hf,?_⟩
  have cmp := eventually_exists_sublevel_equiv_fix_agree hSc hψ hχ hψ0 hχ0
    (fun x hx => (hψz x hx).trans (by rw [he,← hf]; exact (hχz x hx).symm))
    (ι := Empty) (V := Empty.elim) (fun i => i.elim) (fun i => i.elim) hK hKS (by
      intro x hx
      rw [hψoff x (fun h => disjoint_left.1 hdis hx (Or.inl h)),
        hχoff x (fun h => disjoint_left.1 hdis hx (Or.inr h))])
  filter_upwards [cmp,Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with r ⟨g,j,hg,hj,hgS,hjS,hjg,hgj,hlev,_,hfix⟩ hr
  let Φ := PLEquiv.ofInverse g j hg hj hgS hjS hjg hgj
  refine ⟨Φ,?_,fun x hx => Subtype.ext ((hfix x hx).1)⟩
  rw [centralBall_eq_gauge e hBS hψin hψoff hr.2,centralBall_eq_gauge f hB'S hχin hχoff hr.2]
  intro x
  exact ⟨fun hy => ⟨x.2,(hlev x x.2).1.2 hy.2⟩,
    fun hx => ⟨(Φ.toHomeomorph x).2,(hlev x x.2).1.1 hx.2⟩⟩

end TopComb.MW.LML.MarkedFace
