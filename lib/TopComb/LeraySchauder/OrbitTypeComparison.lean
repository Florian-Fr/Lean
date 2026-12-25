module

public import TopComb.LeraySchauder.OrbitTypeZeros
import TopComb.LeraySchauder.IsolatedZeros
import Mathlib.Topology.UrysohnsLemma

/-!
# Comparison of equivariant maps with several orbit types

Let a finite group act by linear isometries on two Euclidean spaces `V` and `W`. Let `Φ` and `Ψ` be
two equivariant maps of the closure of a bounded invariant open set `U`, without zeros on the
frontier, that are equivariantly homotopic without zeros on `N ∩ frontier U`, for a closed invariant
set `N`. The degrees on the vectors fixed by the subgroups `H` satisfy
`deg Φ^H - deg Ψ^H = ∑ b i * (D i).orbitCoeff`, where the sum is over the orbit types in `U \ N` for
which the dimensions of the fixed vectors in `V` and `W` agree, and the integers `b i` do not depend
on `H` (`TopComb.LeraySchauder.exists_rowDegree_sub_eq_sum`).

The extension of the homotopy and the cutoff function are those of
`TopComb.LeraySchauder.card_dvd_brouwerDegree_sub`. The remaining zeros lie outside `N`, and
`TopComb.LeraySchauder.exists_rowDegree_eq_sum` applies to them. This is the relative form for
regions of the degree formula in Theorem 3.1 of A. Kushkuley and Z. Balanov, *Geometric Methods in
Degree Theory for Equivariant Maps* (1996).
-/

@[expose] public section

noncomputable section

open Set Metric Module TauCeti TopComb.OrbitDegree
open scoped Topology

namespace TopComb.LeraySchauder

variable {G V W : Type*} [Group G] [Finite G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
  {τ : G →* (V ≃ₗᵢ[ℝ] V)} {ρ : G →* (W ≃ₗᵢ[ℝ] W)}

/-- The action on `ℝ × V` that is trivial on the first factor. -/
private def lineRep {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (τ : G →* (V ≃ₗᵢ[ℝ] V)) : G →* ((ℝ × V) ≃ₗᵢ[ℝ] (ℝ × V)) where
  toFun g :=
    { toLinearEquiv := (LinearEquiv.refl ℝ ℝ).prodCongr (τ g).toLinearEquiv
      norm_map' := fun p => by
        change ‖(p.1, τ g p.2)‖ = ‖p‖
        rw [Prod.norm_def, Prod.norm_def, (τ g).norm_map] }
  map_one' := by ext p <;> simp
  map_mul' g h := by ext p <;> simp

/-- **Relative degree formula.** Let `Φ` and `Ψ` be equivariant maps on the closure of the bounded
invariant open set `U`, without zeros on the frontier, and let `Λ` be an equivariant homotopy
between them without zeros on `N ∩ frontier U`. Let `dim V^L ≤ dim W^L` for all isotropy groups `L`
of points of `U \ N`, and let `D i` be isotropy models for groups that represent all orbit types in
`U \ N` for which equality holds. There are integers `b i` such that for all subgroups `H` with
`dim V^H = dim W^H` the difference of the degrees on the vectors fixed by `H` is
`∑ i, b i * (D i).orbitCoeff`. -/
theorem exists_rowDegree_sub_eq_sum {ι : Type*} [Fintype ι] {K : ι → Subgroup G}
    (D : ∀ i, IsotropyModel τ ρ (K i)) {U N : Set V} (hU : IsOpen U)
    (hb : Bornology.IsBounded U) (hUi : ∀ g, ∀ x ∈ U, τ g x ∈ U) (hN : IsClosed N)
    (hNi : ∀ g, ∀ x ∈ N, τ g x ∈ N)
    (hd : ∀ x ∈ U, x ∉ N → finrank ℝ (fixedVec τ (isotropyGroup τ x)) ≤
      finrank ℝ (fixedVec ρ (isotropyGroup τ x)))
    (hK : ∀ x ∈ U, x ∉ N → finrank ℝ (fixedVec τ (isotropyGroup τ x)) =
      finrank ℝ (fixedVec ρ (isotropyGroup τ x)) →
        ∃ i, ∃ g : G, isotropyGroup τ x = (K i).map (MulAut.conj g).toMonoidHom) {Φ Ψ : V → W}
    (hΦ : ContinuousOn Φ (closure U)) (hΨ : ContinuousOn Ψ (closure U))
    (hΦe : ∀ g, ∀ x ∈ closure U, Φ (τ g x) = ρ g (Φ x))
    (hΨe : ∀ g, ∀ x ∈ closure U, Ψ (τ g x) = ρ g (Ψ x))
    (hΦ0 : ∀ x ∈ frontier U, Φ x ≠ 0) (hΨ0 : ∀ x ∈ frontier U, Ψ x ≠ 0) {Λ : ℝ × V → W}
    (hΛ : ContinuousOn Λ (Icc 0 1 ×ˢ (N ∩ frontier U)))
    (hΛe : ∀ g, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ N ∩ frontier U, Λ (t, τ g x) = ρ g (Λ (t, x)))
    (hΛ0 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ N ∩ frontier U, Λ (t, x) ≠ 0)
    (hΛΦ : ∀ x ∈ N ∩ frontier U, Λ (0, x) = Φ x) (hΛΨ : ∀ x ∈ N ∩ frontier U, Λ (1, x) = Ψ x) :
    ∃ b : ι → ℤ, ∀ (H : Subgroup G) (L : fixedVec τ H ≃L[ℝ] fixedVec ρ H),
      rowDegree L Φ U - rowDegree L Ψ U = ∑ i, b i * (D i).orbitCoeff L := by
  classical
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  -- Invariance of the closure and the frontier.
  have hUg (g : G) (x : V) : τ g x ∈ U ↔ x ∈ U := by
    refine ⟨fun h => ?_, hUi g x⟩
    have := hUi g⁻¹ _ h
    rwa [rep_inv_apply_self] at this
  have hci (g : G) (x : V) (hx : x ∈ closure U) : τ g x ∈ closure U :=
    map_mem_closure (τ g).continuous hx (hUi g)
  have hfi (g : G) (x : V) (hx : x ∈ frontier U) : τ g x ∈ frontier U := by
    rw [hU.frontier_eq] at hx ⊢
    exact ⟨hci g x hx.1, fun h => hx.2 ((hUg g x).1 h)⟩
  -- An equivariant extension of the two maps and the homotopy.
  obtain ⟨L, hLe, hL⟩ := exists_equivariant_of_family (τ := lineRep τ) (ρ := ρ) (J := Fin 3)
    (D := ![{0} ×ˢ closure U, {1} ×ˢ closure U, Icc 0 1 ×ˢ (N ∩ frontier U)])
    (f := ![fun p => Φ p.2, fun p => Ψ p.2, Λ])
    (Fin.forall_fin_succ.2 ⟨isClosed_singleton.prod isClosed_closure, Fin.forall_fin_two.2
      ⟨isClosed_singleton.prod isClosed_closure, isClosed_Icc.prod (hN.inter isClosed_frontier)⟩⟩)
    (Fin.forall_fin_succ.2 ⟨hΦ.comp continuousOn_snd fun p hp => hp.2, Fin.forall_fin_two.2
      ⟨hΨ.comp continuousOn_snd fun p hp => hp.2, hΛ⟩⟩) (by
      rintro j k g ⟨t, x⟩ hx hgx
      fin_cases j <;> fin_cases k
      · exact hΦe g x hx.2
      · obtain ⟨h1, -⟩ := hx
        obtain ⟨h2, -⟩ := hgx
        exact (zero_ne_one ((show t = 0 from h1).symm.trans (show t = 1 from h2))).elim
      · obtain rfl : t = 0 := hx.1
        exact (hΛΦ _ hgx.2).trans (hΦe g x hx.2)
      · obtain ⟨h1, -⟩ := hx
        obtain ⟨h2, -⟩ := hgx
        exact (zero_ne_one ((show t = 0 from h2).symm.trans (show t = 1 from h1))).elim
      · exact hΨe g x hx.2
      · obtain rfl : t = 1 := hx.1
        exact (hΛΨ _ hgx.2).trans (hΨe g x hx.2)
      · obtain rfl : t = 0 := hgx.1
        exact (hΦe g x (frontier_subset_closure hx.2.2)).trans (congrArg _ (hΛΦ x hx.2).symm)
      · obtain rfl : t = 1 := hgx.1
        exact (hΨe g x (frontier_subset_closure hx.2.2)).trans (congrArg _ (hΛΨ x hx.2).symm)
      · exact hΛe g t hx.1 x hx.2)
  have hLe' (g : G) (t : ℝ) (x : V) : L (t, τ g x) = ρ g (L (t, x)) := hLe g (t, x)
  have hLΦ (x : V) (hx : x ∈ closure U) : L (0, x) = Φ x := hL 0 (x := (0, x)) ⟨rfl, hx⟩
  have hLΨ (x : V) (hx : x ∈ closure U) : L (1, x) = Ψ x := hL 1 (x := (1, x)) ⟨rfl, hx⟩
  have hLK (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : V) (hx : x ∈ N ∩ frontier U) : L (t, x) ≠ 0 := by
    rw [show L (t, x) = Λ (t, x) from hL 2 (x := (t, x)) ⟨ht, hx⟩]
    exact hΛ0 t ht x hx
  -- The zeros of `Ψ` and the points of `N` with a zero in their fibre.
  let T : Set (ℝ × V) := (Icc 0 1 ×ˢ (closure U ∩ N)) ∩ L ⁻¹' {0}
  have hT : IsCompact T := (isCompact_Icc.prod (hb.isCompact_closure.inter_right hN)).inter_right
    (isClosed_singleton.preimage L.continuous)
  let Z : Set V := {x ∈ closure U | L (1, x) = 0}
  have hZ : IsClosed Z := isClosed_closure.inter
    (isClosed_eq (L.continuous.comp (by fun_prop)) continuous_const)
  let C : Set V := Prod.snd '' T ∪ Z
  have hC : IsClosed C := (hT.image continuous_snd).isClosed.union hZ
  have hCi (g : G) (x : V) (hx : x ∈ C) : τ g x ∈ C := by
    rcases hx with ⟨⟨t, y⟩, hy, rfl⟩ | hx
    · refine Or.inl ⟨(t, τ g y), ⟨⟨hy.1.1, hci g y hy.1.2.1, hNi g y hy.1.2.2⟩, ?_⟩, rfl⟩
      change L (t, τ g y) = 0
      rw [hLe', show L (t, y) = 0 from hy.2, map_zero]
    · exact Or.inr ⟨hci g x hx.1, by rw [hLe', hx.2, map_zero]⟩
  have hCf (x : V) (hx : x ∈ frontier U) : x ∉ C := by
    rintro (⟨⟨t, y⟩, hy, rfl⟩ | hx')
    · exact hLK t hy.1.1 y ⟨hy.1.2.2, hx⟩ hy.2
    · exact hΨ0 x hx ((hLΨ x hx'.1).symm.trans hx'.2)
  -- An invariant function, zero on the frontier and one on `C`.
  obtain ⟨h, hhi, hhu⟩ := exists_equivariant_of_family (τ := τ) (ρ := (1 : G →* (ℝ ≃ₗᵢ[ℝ] ℝ)))
    (J := Bool) (D := fun j => bif j then C else frontier U)
    (Bool.forall_bool.2 ⟨isClosed_frontier, hC⟩)
    (f := fun j _ => bif j then 1 else 0) (fun j => continuousOn_const) (by
      rintro (_ | _) (_ | _) g x hx hx'
      · rfl
      · exact (hCf _ (hfi g x hx) hx').elim
      · exact (hCf _ hx' (hCi g x hx)).elim
      · rfl)
  have hh0 (x : V) (hx : x ∈ frontier U) : h x = 0 := hhu false hx
  have hh1 (x : V) (hx : x ∈ C) : h x = 1 := hhu true hx
  have hhi' (g : G) (x : V) : h (τ g x) = h x := hhi g x
  let μ : V → ℝ := fun x => max 0 (min 1 (2 * h x))
  have hμ : Continuous μ := by fun_prop
  have hμI (x : V) : μ x ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hμ1 (x : V) (hx : 1 / 2 ≤ h x) : μ x = 1 := by
    simp only [μ]
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  have hμ0 (x : V) (hx : x ∈ frontier U) : μ x = 0 := by simp [μ, hh0 x hx]
  let Θ : C(V, W) := ⟨fun x => L (μ x, x), by fun_prop⟩
  have hΘe (g : G) (x : V) : Θ (τ g x) = ρ g (Θ x) := by
    change L (μ (τ g x), τ g x) = _
    simp only [μ, hhi', hLe']
    rfl
  have hΘΦ (x : V) (hx : x ∈ frontier U) : Θ x = Φ x := by
    change L (μ x, x) = _
    rw [hμ0 x hx, hLΦ x (frontier_subset_closure hx)]
  have hΘΨ (x : V) (hx : x ∈ closure U) (h1 : 1 / 2 ≤ h x) : Θ x = Ψ x := by
    change L (μ x, x) = _
    rw [hμ1 x h1, hLΨ x hx]
  have hΨC (x : V) (hx : x ∈ closure U) (h1 : Ψ x = 0) : x ∈ C :=
    Or.inr ⟨hx, (hLΨ x hx).trans h1⟩
  have hNC (x : V) (hx : x ∈ closure U) (hxN : x ∈ N) (h1 : Θ x = 0) : h x = 1 :=
    hh1 x (Or.inl ⟨(μ x, x), ⟨⟨hμI x, hx, hxN⟩, h1⟩, rfl⟩)
  have hhalf (x : V) (hx : x ∈ closure U) (h1 : 1 / 2 ≤ h x) (h2 : Θ x = 0) : h x = 1 :=
    hh1 x (hΨC x hx ((hΘΨ x hx h1).symm.trans h2))
  have hΘ0 (x : V) (hx : x ∈ frontier U) : Θ x ≠ 0 := by
    rw [hΘΦ x hx]; exact hΦ0 x hx
  -- The parts where the invariant function is large and small.
  let U₁ : Set V := U ∩ {x | 1 / 2 < h x}
  let U₂ : Set V := (U ∩ {x | h x < 1 / 2}) \ N
  have hU₁ : IsOpen U₁ := hU.inter (isOpen_lt continuous_const h.continuous)
  have hU₂ : IsOpen U₂ := (hU.inter (isOpen_lt h.continuous continuous_const)).sdiff hN
  have hU₂U : U₂ ⊆ U := sdiff_subset.trans inter_subset_left
  have hle (x : V) (hx : x ∈ closure U₂) : h x ≤ 1 / 2 := by
    have : closure U₂ ⊆ {x | h x ≤ 1 / 2} := closure_minimal
      (fun y hy => (show h y < 1 / 2 from hy.1.2).le) (isClosed_le h.continuous continuous_const)
    exact this hx
  have hfr (x : V) (hx : x ∈ frontier U₂) : Θ x ≠ 0 := by
    intro h1
    have hx' : x ∈ closure U := closure_mono hU₂U (frontier_subset_closure hx)
    have hxh := hle x (frontier_subset_closure hx)
    by_cases hxU : x ∈ U
    · by_cases hxN : x ∈ N
      · rw [hNC x hx' hxN h1] at hxh
        norm_num at hxh
      · rcases hxh.eq_or_lt with h2 | h2
        · have := hhalf x hx' h2.ge h1
          rw [h2] at this
          norm_num at this
        · exact (hU₂.frontier_eq ▸ hx).2 ⟨⟨hxU, h2⟩, hxN⟩
    · exact hΘ0 x (hU.frontier_eq ▸ ⟨hx', hxU⟩) h1
  obtain ⟨b, hbd⟩ := exists_rowDegree_eq_sum D hU₂ (hb.subset hU₂U)
    (fun g x hx => ⟨⟨hUi g x hx.1.1, by rw [mem_ofPred_eq, hhi']; exact hx.1.2⟩, fun h1 => hx.2 (by
      have := hNi g⁻¹ _ h1
      rwa [rep_inv_apply_self] at this)⟩)
    (fun x hx => hd x hx.1.1 hx.2) (fun x hx => hK x hx.1.1 hx.2) Θ hΘe hfr
  refine ⟨b, fun H M => ?_⟩
  have e1 : rowDegree M Φ U = rowDegree M Θ U :=
    rowDegree_congr_frontier M hU hb hΦ Θ.continuous.continuousOn
      (fun x hx g => hΦe g x (frontier_subset_closure hx)) hΦ0 fun x hx => (hΘΦ x hx).symm
  have e2 : rowDegree M Θ U = rowDegree M Θ U₁ + rowDegree M Θ U₂ := by
    refine rowDegree_eq_add M hU hb Θ.continuous.continuousOn (fun x _ g => hΘe g x) hΘ0 hU₁ hU₂
      inter_subset_left hU₂U (fun x hx h1 => ?_)
      (disjoint_left.2 fun x h1 h2 => absurd (show 1 / 2 < h x from h1.2)
        (show h x < 1 / 2 from h2.1.2).not_gt)
    rcases lt_or_ge (h x) (1 / 2) with h2 | h2
    · refine Or.inr ⟨⟨hx, h2⟩, fun h3 => ?_⟩
      rw [hNC x (subset_closure hx) h3 h1] at h2
      norm_num at h2
    · refine Or.inl ⟨hx, ?_⟩
      change 1 / 2 < h x
      rw [hhalf x (subset_closure hx) h2 h1]
      norm_num
  have e3 : rowDegree M Θ U₁ = rowDegree M Ψ U := by
    rw [rowDegree_congr M (U := U₁) fun x hx =>
      hΘΨ x (subset_closure hx.1) (le_of_lt (show 1 / 2 < h x from hx.2))]
    refine (rowDegree_eq_of_subset M hU hb hΨ (fun x hx g => hΨe g x hx) hΨ0 hU₁ inter_subset_left
      fun x hx h1 => ⟨hx, ?_⟩).symm
    change 1 / 2 < h x
    rw [hh1 x (hΨC x (subset_closure hx) h1)]
    norm_num
  rw [e1, e2, e3, add_sub_cancel_left]
  exact hbd H M

end TopComb.LeraySchauder
