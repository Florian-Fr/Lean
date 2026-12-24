module

public import TopComb.EquivariantHomotopy.RepresentationSpheresLie.HopfTheorem
public import TopComb.EquivariantHomotopy.SphereDegreesLie.WeylSphere
import Mathlib.Algebra.Module.Submodule.Union

/-!
# Realization of degree functions on spheres of unitary representations of compact Lie groups

Let `V` and `W` be unitary representations of a compact Lie group `G` with `dim V^H = dim W^H` for
all closed subgroups `H`. The degrees `d(f^H)` of a `G`-map `f : S(V) → S(W)` at the closed
subgroups `H` with finite `WH = NH/H` are changed by an induction over the orbit types, from the
large to the small isotropy groups.

* `TopComb.UnitaryRep.exists_mem_fixed_stabilizer_eq`: if `WH` is finite and `V^H ≠ 0`, there is an
  isotropy group `K ⊇ H` with `V^K = V^H`.
* `TopComb.UnitaryRep.exists_fixedDegree_eq_of_modEq`: a `G`-map `S(V) → S(W)` can be changed at the
  points of one orbit type `G/H` and at the smaller orbit types so that `d(f^H)` becomes any given
  integer in its class modulo `|WH|`.
* `TopComb.UnitaryRep.exists_fixedDegree_eq_of_steps`: a function `z` on the closed subgroups with
  finite Weyl group is a degree function if the value `z(H)` has the correct residue class modulo
  `|WH|` in each step of the induction.

See T. tom Dieck, *Transformation Groups*, II (5.17), (5.18), pp. 137–138. For finite groups this is
`TopComb.UnitaryRep.exists_fixedDegree_eq`.
-/

@[expose] public section

noncomputable section

open Set Metric Module MulAction Topology

namespace TopComb.UnitaryRep

open HomotopyRep

variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] {V W : Type}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : G →* (V ≃ₗᵢ[ℂ] V)} {σ : G →* (W ≃ₗᵢ[ℂ] W)}

/-- **The isotropy group belonging to `H`** (tom Dieck, p. 137). Let `H` be a closed subgroup of a
compact Lie group with finite `WH` and `V^H ≠ 0`. There is a point `x` of `S(V)^H` such that
`V^K = V^H` for its isotropy group `K`. -/
theorem exists_mem_fixed_stabilizer_eq (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hρ : Continuous fun p : G × V ↦ ρ p.1 p.2) {H : Subgroup G} (hH : IsClosed (H : Set G))
    (hW : Finite (NormalizerQuotient H)) (h0 : finrank ℂ (fixed ρ H) ≠ 0) :
    ∃ x : Sphere ρ, H ≤ stabilizer G x ∧ fixed ρ (stabilizer G x) = fixed ρ H := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  have := FiniteFixedOrbits.of_isFiniteDimRealLieGroup hG
  have := continuousSMul_sphere hρ
  have hM := isGENR_sphere hρ
  have := hM.isENR.metrizableSpace
  let ℒ : Set (Subgroup G) := {L | ∃ x ∈ fixedPoints H (Sphere ρ), stabilizer G x = L}
  have hℒ : ℒ.Finite := finite_isotropyGroups_fixedPoints hH hW
    (fun x ↦ isClosed_stabilizer_of_continuousSMul x) (hM.finite_range_orbitTypeOf hG)
  let bad : Set (Subgroup G) := {L ∈ ℒ | ¬ fixed ρ H ≤ fixed ρ L}
  have : Finite bad := (hℒ.subset (sep_subset _ _)).to_subtype
  have : Nontrivial (fixed ρ H) := finrank_pos_iff.1 (Nat.pos_of_ne_zero h0)
  let P : Option bad → Submodule ℂ (fixed ρ H)
    | none => ⊥
    | some L => (fixed ρ L.1).comap (fixed ρ H).subtype
  have hP (i) : P i ≠ ⊤ := by
    cases i with
    | none => exact bot_ne_top
    | some L => exact fun he ↦ L.2.2 fun v hv ↦ (he.ge trivial : (⟨v, hv⟩ : fixed ρ H) ∈ P (some L))
  obtain ⟨v, hv⟩ := Submodule.exists_forall_notMem_of_forall_ne_top P hP
  have hv0 : ‖(v : V)‖ ≠ 0 := norm_ne_zero_iff.2 fun he ↦ hv none (show v = 0 from Subtype.ext he)
  let x : Sphere ρ := ⟨((‖(v : V)‖⁻¹ : ℝ) : ℂ) • (v : V), by
    rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real, norm_inv, norm_norm,
      inv_mul_cancel₀ hv0]⟩
  have hc : ((‖(v : V)‖⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (inv_ne_zero hv0)
  have hx (L : Subgroup G) : L ≤ stabilizer G x ↔ (v : V) ∈ fixed ρ L := by
    rw [← (fixed ρ L).smul_mem_iff hc]
    exact ⟨fun h g hg ↦ congrArg Subtype.val (h hg), fun h g hg ↦ Sphere.ext (h g hg)⟩
  have hHx : H ≤ stabilizer G x := (hx H).2 v.2
  refine ⟨x, hHx, le_antisymm (fixed_antitone hHx) ?_⟩
  by_contra hbad
  exact hv (some ⟨_, ⟨x, fun g ↦ hHx g.2, rfl⟩, hbad⟩) ((hx _).1 le_rfl)

/-- **A change of the degree at one orbit type.** Let `V` and `W` be unitary representations of the
compact Lie group `G` with `dim V^K = dim W^K` for the closed subgroups `K`, and `H` an isotropy
group of `S(V)` with finite `WH`. Let `f : S(V) → S(W)` be a `G`-map. For each integer
`d ≡ d(f^H)` modulo `|WH|` there is a `G`-map `k` with `d(k^H) = d` which agrees with `f` at the
points whose isotropy group is not conjugate to a subgroup of `H`. -/
theorem exists_fixedDegree_eq_of_modEq (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hρ : Continuous fun p : G × V ↦ ρ p.1 p.2) (hσ : Continuous fun p : G × W ↦ σ p.1 p.2)
    (h : ∀ K : Subgroup G, IsClosed (K : Set G) → finrank ℂ (fixed ρ K) = finrank ℂ (fixed σ K))
    {H : Subgroup G} (hH : H ∈ isotropyTypes G (Sphere ρ)) (hW : Finite (NormalizerQuotient H))
    (f : GMap G (Sphere ρ) (Sphere σ)) {d : ℤ}
    (hd : d ≡ fixedDegree (ofGMap f) H [ZMOD Nat.card (NormalizerQuotient H)]) :
    ∃ k : GMap G (Sphere ρ) (Sphere σ), fixedDegree (ofGMap k) H = d ∧
      ∀ x, ¬ orbitTypeOf G x ≤ OrbitType.mk H → k.1 x = f.1 x := by
  have := hG.isTopologicalGroup
  have := continuousSMul_sphere hρ
  have := continuousSMul_sphere hσ
  have hM := isGENR_sphere hρ
  have := hM.isENR.metrizableSpace
  have := (isGENR_sphere hσ).isENR.metrizableSpace
  have hcl (x : Sphere ρ) : IsClosed (stabilizer G x : Set G) :=
    isClosed_stabilizer_of_continuousSMul x
  have hHc : IsClosed (H : Set G) := by
    obtain ⟨x, rfl⟩ := hH
    exact hcl x
  have hE : IsClosed ((⊥ : SubMulAction G (Sphere ρ)) : Set (Sphere ρ)) := isClosed_empty
  have hEG : IsGENR G (⊥ : SubMulAction G (Sphere ρ)) := .inl ⟨fun x ↦ x.2⟩
  let Φ : Set (OrbitType G) := {τ | ¬ τ ≤ OrbitType.mk H}
  have hΦ : IsUpperSet Φ := fun τ τ' hτ hτ' h' ↦ hτ' (hτ.trans h')
  have hlt : ∀ τ, OrbitType.mk H < τ → τ ∈ Φ := fun τ hτ ↦ not_le_of_gt hτ
  have hlt' : ∀ L, H < L → OrbitType.mk L ∈ Φ := fun L hL ↦
    hlt _ (orbitType_mk_lt_mk_of_lt hHc hL)
  have h2 := hM.withTypesIn hG hE hEG hΦ
  have h3 := hM.withTypesIn hG hE hEG (isUpperSet_insert_of_lt hΦ hHc hlt)
  obtain ⟨g, hg, hgf, hgd⟩ := exists_weylMap hG hρ hσ hH hW (h H hHc) f hd
  obtain ⟨F, hFc, hFG, hFf, hFg⟩ := exists_glue_fixedPoints_of_isClosed (T := Unit)
    (B := withTypesIn ⊥ Φ) h2.1 (isClosed_fixedPoints_of_subgroup H)
    (fun y hy hy' ↦ stabilizer_eq_of_notMem_withTypesIn hlt' hy hy') (fun p ↦ f.1 p.2)
    (by fun_prop) (fun g _ x _ ↦ f.2 g x) (g.comp ContinuousMap.snd) (fun w _ x ↦ hg w x)
    fun _ x hx ↦ (congrArg Subtype.val (hgf x fun hx' ↦ by
      rcases hx with hx | hx
      · exact hx
      · exact hx (congrArg OrbitType.mk hx').le)).symm
  let B := withTypesIn (⊥ : SubMulAction G (Sphere ρ)) (insert (OrbitType.mk H) Φ)
  have hB (y : Sphere ρ) (hy : y ∈ B) :
      y ∈ withTypesIn ⊥ Φ ∨ orbitTypeOf G y = OrbitType.mk H := by
    rcases hy with hy | hy | hy
    exacts [.inl (.inl hy), .inr hy, .inl (.inr hy)]
  obtain ⟨k, hkG, hk⟩ := exists_extension_sphere hG hρ B h3.1 h3.2 (Y := Sphere σ)
    (fun x _ ↦ by
      have h4 : realDim σ (stabilizer G x) = realDim ρ (stabilizer G x) := by
        rw [realDim_eq, realDim_eq, h _ (hcl x)]
      have h5 := two_le_realDim (ρ := ρ) (H := stabilizer G x) ⟨x, rfl⟩
      rw [← h4]
      exact isConnBelow_fixedPoints_sphere (by omega))
    ⟨fun x : B ↦ F ((), x), hFc.comp_continuous (f := fun x : B ↦ ((), (x : Sphere ρ)))
      (by fun_prop) fun x ↦ ⟨mem_univ _, hB x x.2⟩⟩ fun g x ↦ hFG g () x (hB x x.2)
  refine ⟨⟨k, hkG⟩, hgd _ (ContinuousMap.ext fun x ↦ Subtype.ext ?_), fun x hx ↦ ?_⟩
  · have hxB : (x : Sphere ρ) ∈ B := by
      by_cases hx : (x : Sphere ρ) ∈ withTypesIn ⊥ Φ
      · exact hx.imp id .inr
      · exact .inr (.inl (congrArg OrbitType.mk (stabilizer_eq_of_notMem_withTypesIn hlt' x.2 hx)))
    exact (hk ⟨x, hxB⟩).trans (hFg () x)
  · exact (hk ⟨x, .inr (.inr hx)⟩).trans (hFf () x (.inr hx))

/-- There is a `G`-map `S(V) → S(W)` if `dim V^H = dim W^H` for all closed subgroups `H`. -/
theorem nonempty_gMap_sphere (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hρ : Continuous fun p : G × V ↦ ρ p.1 p.2) (hσ : Continuous fun p : G × W ↦ σ p.1 p.2)
    (h : ∀ K : Subgroup G, IsClosed (K : Set G) → finrank ℂ (fixed ρ K) = finrank ℂ (fixed σ K)) :
    Nonempty (GMap G (Sphere ρ) (Sphere σ)) := by
  have := continuousSMul_sphere hρ
  have := continuousSMul_sphere hσ
  have := hG.isTopologicalGroup
  have := (isGENR_sphere hρ).isENR.metrizableSpace
  have hE : IsEmpty (⊥ : SubMulAction G (Sphere ρ)) := ⟨fun x ↦ x.2⟩
  obtain ⟨k, hkG, -⟩ := exists_extension_sphere hG hρ (⊥ : SubMulAction G (Sphere ρ))
    isClosed_empty (.inl hE) (Y := Sphere σ) (fun x _ ↦ by
      have h4 : realDim σ (stabilizer G x) = realDim ρ (stabilizer G x) := by
        rw [realDim_eq, realDim_eq, h _ (isClosed_stabilizer_of_continuousSMul x)]
      have h5 := two_le_realDim (ρ := ρ) (H := stabilizer G x) ⟨x, rfl⟩
      rw [← h4]
      exact isConnBelow_fixedPoints_sphere (by omega))
    ⟨fun x ↦ hE.elim x, continuous_of_const fun x ↦ hE.elim x⟩ fun _ x ↦ hE.elim x
  exact ⟨⟨k, hkG⟩⟩

/-- **Realization of degree functions** (tom Dieck, II (5.17), (5.18)). Let `V` and `W` be unitary
representations of the compact Lie group `G` with `dim V^H = dim W^H` for all closed subgroups `H`.
Let `z` be a function on the closed subgroups with finite Weyl group, invariant under conjugation,
with `z(H) = 1` if `V^H = 0` and `z(H) = z(L)` if `V^H = V^L`. Suppose that for each isotropy group
`H` of `S(V)` with finite `WH` and each `G`-map `f : S(V) → S(W)` with `d(f^L) = z(L)` for all
closed `L > H` we have `z(H) ≡ d(f^H)` modulo `|WH|`. Then there is a `G`-map `f` with
`d(f^H) = z(H)` for all closed `H` with finite `WH`. -/
theorem exists_fixedDegree_eq_of_steps (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hρ : Continuous fun p : G × V ↦ ρ p.1 p.2) (hσ : Continuous fun p : G × W ↦ σ p.1 p.2)
    (h : ∀ K : Subgroup G, IsClosed (K : Set G) → finrank ℂ (fixed ρ K) = finrank ℂ (fixed σ K))
    {z : Subgroup G → ℤ}
    (hconj : ∀ (g : G) (H : Subgroup G), IsClosed (H : Set G) → Finite (NormalizerQuotient H) →
      z (mapConjSubgroup g H) = z H)
    (hzero : ∀ H : Subgroup G, IsClosed (H : Set G) → Finite (NormalizerQuotient H) →
      finrank ℂ (fixed ρ H) = 0 → z H = 1)
    (hfix : ∀ H L : Subgroup G, IsClosed (H : Set G) → Finite (NormalizerQuotient H) →
      IsClosed (L : Set G) → Finite (NormalizerQuotient L) → fixed ρ H = fixed ρ L → z H = z L)
    (hstep : ∀ H ∈ isotropyTypes G (Sphere ρ), Finite (NormalizerQuotient H) →
      ∀ f : EquivariantMap G (Sphere ρ) (Sphere σ),
        (∀ L : Subgroup G, IsClosed (L : Set G) → H < L → fixedDegree f L = z L) →
          z H ≡ fixedDegree f H [ZMOD Nat.card (NormalizerQuotient H)]) :
    ∃ f : EquivariantMap G (Sphere ρ) (Sphere σ), ∀ H : Subgroup G, IsClosed (H : Set G) →
      Finite (NormalizerQuotient H) → fixedDegree f H = z H := by
  have := hG.isTopologicalGroup
  have := continuousSMul_sphere hρ
  have hM := isGENR_sphere hρ
  have := hM.isENR.metrizableSpace
  have hcl (x : Sphere ρ) : IsClosed (stabilizer G x : Set G) :=
    isClosed_stabilizer_of_continuousSMul x
  -- the values at the isotropy groups determine the values at the other groups
  have hred (f : GMap G (Sphere ρ) (Sphere σ)) (L : Subgroup G) (hL : IsClosed (L : Set G))
      (hLW : Finite (NormalizerQuotient L))
      (hf : ∀ x : Sphere ρ, L ≤ stabilizer G x → Finite (NormalizerQuotient (stabilizer G x)) →
        fixedDegree (ofGMap f) (stabilizer G x) = z (stabilizer G x)) :
      fixedDegree (ofGMap f) L = z L := by
    by_cases h0 : finrank ℂ (fixed ρ L) = 0
    · rw [hzero L hL hLW h0]
      exact fixedDegree_of_finrank_eq_zero _ h0 ((h L hL).symm.trans h0)
    · obtain ⟨x, hx, hxL⟩ := exists_mem_fixed_stabilizer_eq hG hρ hL hLW h0
      have hW' := finite_normalizerQuotient_of_map_conj_le hG hL (hcl x) hLW (g := 1) (by
        rwa [map_one, show (1 : MulAut G).toMonoidHom = MonoidHom.id G from rfl, Subgroup.map_id])
      rw [hfix L _ hL hLW (hcl x) hW' hxL.symm, ← hf x hx hW']
      exact fixedDegree_eq_of_finrank_eq _ hx (by rw [hxL])
        (by rw [← h _ (hcl x), ← h _ hL, hxL])
  obtain ⟨f₀⟩ := nonempty_gMap_sphere hG hρ hσ h
  obtain ⟨f, hf⟩ := hM.withTypesIn_induction hG (A := ⊥) (Φ := univ)
    (P := fun B ↦ ∃ f : GMap G (Sphere ρ) (Sphere σ), ∀ x ∈ B,
      Finite (NormalizerQuotient (stabilizer G x)) →
        fixedDegree (ofGMap f) (stabilizer G x) = z (stabilizer G x))
    ⟨f₀, fun x hx ↦ (hx : False).elim⟩ isUpperSet_univ (by
    rintro x Φ' - hΦ' - - hxΦ' hlt ⟨f, hf⟩
    rcases finite_or_infinite (NormalizerQuotient (stabilizer G x)) with hW | hW
    · have hlt' (L : Subgroup G) (hL : IsClosed (L : Set G)) (hxL : stabilizer G x < L) :
          fixedDegree (ofGMap f) L = z L := by
        refine hred f L hL (finite_normalizerQuotient_of_map_conj_le hG (hcl x) hL hW (g := 1) (by
          rw [map_one, show (1 : MulAut G).toMonoidHom = MonoidHom.id G from rfl, Subgroup.map_id]
          exact hxL.le)) fun y hy hyW ↦ hf y (.inr (hlt _ ?_)) hyW
        exact orbitType_mk_lt_mk_of_lt (hcl x) (hxL.trans_le hy)
      obtain ⟨k, hk, hkf⟩ := exists_fixedDegree_eq_of_modEq hG hρ hσ h ⟨x, rfl⟩ hW f
        (hstep _ ⟨x, rfl⟩ hW (ofGMap f) hlt')
      refine ⟨k, fun y hy hyW ↦ ?_⟩
      rcases hy with hy | hy | hy
      · exact (hy : False).elim
      · obtain ⟨g, hg⟩ := orbitType_mk_eq_mk_iff.1 hy.symm
        rw [← hg]
        exact (fixedDegree_mapConjSubgroup _ g _).trans (hk.trans (hconj g _ (hcl x) hW).symm)
      · rw [← hf y (.inr hy) hyW]
        refine fixedDegree_congr fun u hu ↦ hkf u fun hux ↦ hxΦ' (hΦ' ?_ hy)
        exact (orbitType_mk_mono fun g hg ↦ hu ⟨g, hg⟩).trans hux
    · refine ⟨f, fun y hy hyW ↦ ?_⟩
      rcases hy with hy | hy | hy
      · exact (hy : False).elim
      · obtain ⟨e⟩ := nonempty_mulEquiv_normalizerQuotient hy
        exact (not_finite_iff_infinite.2 (e.toEquiv.infinite_iff.2 hW) hyW).elim
      · exact hf y (.inr hy) hyW)
  exact ⟨ofGMap f, fun H hH hW ↦ hred f H hH hW fun x _ hxW ↦ hf x (.inr trivial) hxW⟩

end TopComb.UnitaryRep
