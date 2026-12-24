module

public import TopComb.EquivariantHopf.OrientedEquivalences.Universes
public import PaperLib.RepresentationTheory.BurnsideRing.OrbitType

/-!
# Equivariant maps of representation spheres with prescribed fixed point degrees

Let `V` and `W` be unitary representations of a finite group `G` with `dim V^H = dim W^H` for all
subgroups `H`, and let `z` be a function on the conjugacy classes of subgroups with `z(H) = 1` if
`V^H = 0` and `z(H) = z(L)` if `V^H = V^L`. Suppose that the degrees `d(g^L) = z(L)`, `L > H`, of a
`G`-map `g : S(V) → S(W)` imply `d(g^H) ≡ z(H)` modulo `|WH|`. Then `z` is the degree function of a
`G`-map (`TopComb.UnitaryRep.exists_fixedDegree_eq`). The map is constructed by induction over the
orbit types with the equivariant Hopf theorem.

T. tom Dieck, *Transformation Groups*, de Gruyter 1987, II (5.17), (5.18), p. 138.
-/

@[expose] public section

noncomputable section

open Set Metric Module MulAction

namespace TopComb.UnitaryRep

open HomotopyRep

section Lowest

variable {G V W : Type} [Group G] [Finite G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : G →* (V ≃ₗᵢ[ℂ] V)} {σ : G →* (W ≃ₗᵢ[ℂ] W)}

/-- The induction over the orbit types for a function `z` on the conjugacy classes of subgroups,
for groups and representations in the lowest universe. -/
theorem exists_fixedDegree_eq_lowest
    (h : ∀ H, finrank ℂ (fixed ρ H) = finrank ℂ (fixed σ H)) (z : Subgroup G → ℤ)
    (hconj : ∀ g H, z (mapConjSubgroup g H) = z H)
    (hzero : ∀ H, finrank ℂ (fixed ρ H) = 0 → z H = 1)
    (hfix : ∀ H L, fixed ρ H = fixed ρ L → z H = z L)
    (hstep : ∀ (H : Subgroup G) (g : EquivariantMap G (Sphere ρ) (Sphere σ)),
      (∀ L, H < L → fixedDegree g L = z L) →
        fixedDegree g H ≡ z H [ZMOD Nat.card H.WeylGroup]) :
    ∃ g : EquivariantMap G (Sphere ρ) (Sphere σ), ∀ H, fixedDegree g H = z H := by
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have h0 : IsClosedFamily (∅ : Set (Subgroup G)) :=
    ⟨fun _ h ↦ absurd h (notMem_empty _), fun _ h ↦ absurd h (notMem_empty _)⟩
  obtain ⟨g₀⟩ := nonempty_equivariantMap h
  obtain ⟨g, hg⟩ := h0.induction
    (P := fun 𝔉 ↦ ∃ g : EquivariantMap G (Sphere ρ) (Sphere σ), ∀ L ∈ 𝔉, fixedDegree g L = z L)
    ⟨g₀, fun _ h ↦ absurd h (notMem_empty _)⟩ (by
    rintro 𝔉 H h𝔉 hH hH' - ⟨g, hg⟩
    suffices hs : ∃ k : EquivariantMap G (Sphere ρ) (Sphere σ), fixedDegree k H = z H ∧
        ∀ L ∈ 𝔉, fixedDegree k L = z L by
      obtain ⟨k, h1, h2⟩ := hs
      refine ⟨k, ?_⟩
      rintro L (hL | ⟨a, rfl⟩)
      · exact h2 L hL
      · exact (fixedDegree_mapConjSubgroup k a H).trans (h1.trans (hconj a H).symm)
    have hX := geometric_sphere ρ
    rcases Nat.eq_zero_or_pos (realDim ρ H) with hz | hz
    · have h1 : finrank ℂ (fixed ρ H) = 0 := by
        rw [realDim_eq] at hz
        omega
      exact ⟨g, (fixedDegree_of_finrank_eq_zero g h1 ((h H).symm.trans h1)).trans
        (hzero H h1).symm, hg⟩
    obtain ⟨x, hx⟩ := hX.exists_stabilizer_eq_dimHull hz
    obtain ⟨⟨hle, hd⟩, -⟩ := hX.isGreatest_dimHull H
    rcases hle.eq_or_lt with he | hlt
    · have hi : H ∈ isotropyTypes G (Sphere ρ) := ⟨x, hx.trans he.symm⟩
      obtain ⟨k, h1, h2⟩ := exists_fixedDegree_eq_of_family h g hi h𝔉 hH hH'
        (hstep H g fun L hL ↦ hg L (hH' L hL)).symm
      exact ⟨k, h1, fun L hL ↦ (h2 L hL).trans (hg L hL)⟩
    · have h1 : finrank ℂ (fixed ρ (dimHull (realDim ρ) H)) = finrank ℂ (fixed ρ H) := by
        rw [realDim_eq, realDim_eq] at hd
        omega
      exact ⟨g, ((fixedDegree_eq_of_finrank_eq g hle h1 (by rw [← h, h1, h])).trans
        (hg _ (hH' _ hlt))).trans
          (hfix _ _ (Submodule.eq_of_le_of_finrank_eq (fixed_antitone hle) h1)), hg⟩)
  exact ⟨g, fun H ↦ hg H (mem_univ H)⟩

end Lowest

section Transport

variable {G G' : Type*} [Group G] [Group G']

/-- The Weyl groups of corresponding subgroups of isomorphic groups have the same order. -/
theorem card_weylGroup_map (c : G' ≃* G) (H : Subgroup G') :
    Nat.card (H.map c.toMonoidHom).WeylGroup = Nat.card H.WeylGroup :=
  (Nat.card_congr (H.normalizerQuotientEquivMap c).toEquiv).symm

/-- An isomorphism of groups carries conjugate subgroups to conjugate subgroups. -/
theorem map_conj_map (c : G' ≃* G) (g : G') (H : Subgroup G') :
    (H.map (MulAut.conj g).toMonoidHom).map c.toMonoidHom =
      (H.map c.toMonoidHom).map (MulAut.conj (c g)).toMonoidHom := by
  rw [Subgroup.map_map, Subgroup.map_map]
  congr 1
  ext x
  simp

end Transport

variable {G : Type*} [Group G] {V W : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [FiniteDimensional ℂ W] {ρ : G →* (V ≃ₗᵢ[ℂ] V)} {σ : G →* (W ≃ₗᵢ[ℂ] W)}

theorem apply_conj {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    (τ : G →* (U ≃ₗᵢ[ℂ] U)) (g h : G) (u : U) :
    τ g⁻¹ (τ (MulAut.conj g h) u) = τ h (τ g⁻¹ u) := by
  have h2 : g⁻¹ * MulAut.conj g h = h * g⁻¹ := by rw [MulAut.conj_apply]; group
  exact (DFunLike.congr_fun (map_mul τ _ _) u).symm.trans
    ((congrArg (fun k ↦ τ k u) h2).trans (DFunLike.congr_fun (map_mul τ _ _) u))

/-- **The degrees at conjugate subgroups agree**: `d(f^K) = d(f^H)` for `K = g H g⁻¹`. -/
theorem fixedDegree_conj (f : EquivariantMap G (Sphere ρ) (Sphere σ)) (g : G) (H : Subgroup G) :
    fixedDegree f (H.map (MulAut.conj g).toMonoidHom) = fixedDegree f H := by
  rw [fixedDegree_eq, fixedDegree_eq]
  exact (RadialMap.complexDegree_congr (fixedTransport (MulAut.conj g) (ρ g⁻¹) (apply_conj ρ g) H)
    (fixedTransport (MulAut.conj g) (σ g⁻¹) (apply_conj σ g) H) _ _
      fun v ↦ Subtype.ext (radial_equivariant f g⁻¹ (v : V))).symm

variable [Finite G]

/-- **Realization of degree functions** (tom Dieck, II(5.17), (5.18)). Let `dim V^H = dim W^H` for
all subgroups `H` of the finite group `G`. Let `z` be a function on the conjugacy classes of
subgroups with `z(H) = 1` if `V^H = 0` and `z(H) = z(L)` if `V^H = V^L`. Suppose that for each `H`
and each `G`-map `g : S(V) → S(W)` with `d(g^L) = z(L)` for all `L > H` we have `d(g^H) ≡ z(H)`
modulo `|WH|`. Then there is a `G`-map `g` with `d(g^H) = z(H)` for all `H`. -/
theorem exists_fixedDegree_eq
    (h : ∀ H, finrank ℂ (fixed ρ H) = finrank ℂ (fixed σ H)) (z : Subgroup G → ℤ)
    (hconj : ∀ g H, z (H.map (MulAut.conj g).toMonoidHom) = z H)
    (hzero : ∀ H, finrank ℂ (fixed ρ H) = 0 → z H = 1)
    (hfix : ∀ H L, fixed ρ H = fixed ρ L → z H = z L)
    (hstep : ∀ (H : Subgroup G) (g : EquivariantMap G (Sphere ρ) (Sphere σ)),
      (∀ L, H < L → fixedDegree g L = z L) →
        fixedDegree g H ≡ z H [ZMOD Nat.card H.WeylGroup]) :
    ∃ g : EquivariantMap G (Sphere ρ) (Sphere σ), ∀ H, fixedDegree g H = z H := by
  obtain ⟨G', _, _, ⟨c'⟩⟩ := Finite.exists_type_univ_nonempty_mulEquiv.{_, 0} G
  let c : G' ≃* G := c'.symm
  let a := (stdOrthonormalBasis ℂ V).repr
  let b := (stdOrthonormalBasis ℂ W).repr
  have hV (H : Subgroup G') : finrank ℂ (fixed (coordRep ρ c a) H) =
      finrank ℂ (fixed ρ (H.map c.toMonoidHom)) :=
    (fixedTransport c a (coordRep_apply c a) H).toLinearEquiv.finrank_eq.symm
  have hW (H : Subgroup G') : finrank ℂ (fixed (coordRep σ c b) H) =
      finrank ℂ (fixed σ (H.map c.toMonoidHom)) :=
    (fixedTransport c b (coordRep_apply c b) H).toLinearEquiv.finrank_eq.symm
  have hle {H L : Subgroup G'} (he : fixed (coordRep ρ c a) H ≤ fixed (coordRep ρ c a) L) :
      fixed ρ (H.map c.toMonoidHom) ≤ fixed ρ (L.map c.toMonoidHom) := fun v hv ↦
    ((fixedTransport c a (coordRep_apply c a) L).symm
      ⟨a v, he ((fixedTransport c a (coordRep_apply c a) H) ⟨v, hv⟩).2⟩).2 |> fun h2 ↦ by
        have h3 : (((fixedTransport c a (coordRep_apply c a) L).symm
          ⟨a v, he ((fixedTransport c a (coordRep_apply c a) H) ⟨v, hv⟩).2⟩ : fixed ρ _) : V) = v :=
          a.symm_apply_apply v
        rwa [h3] at h2
  obtain ⟨g', hg'⟩ := exists_fixedDegree_eq_lowest (ρ := coordRep ρ c a) (σ := coordRep σ c b)
    (fun H ↦ by rw [hV, hW, h]) (fun H ↦ z (H.map c.toMonoidHom))
    (fun g H ↦ by rw [mapConjSubgroup, map_conj_map, hconj])
    (fun H hH ↦ hzero _ ((hV H).symm.trans hH))
    (fun H L he ↦ hfix _ _ (le_antisymm (hle he.le) (hle he.ge))) (fun H g hg ↦ by
      obtain ⟨k, hk⟩ := exists_transport (ρ' := ρ) (σ' := σ) c.symm a.symm b.symm
        (coordRep_symm_apply c a) (coordRep_symm_apply c b) g
      have hs (L : Subgroup G') : fixedDegree k (L.map c.toMonoidHom) = fixedDegree g L := by
        rw [hk, Subgroup.map_map]
        congr 1
        convert Subgroup.map_id L
        ext x
        simp
      rw [← hs, ← card_weylGroup_map c]
      refine hstep _ k fun L hL ↦ ?_
      have hL' : (L.comap c.toMonoidHom).map c.toMonoidHom = L :=
        Subgroup.map_comap_eq_self_of_surjective c.surjective L
      rw [← hL', hs]
      refine hg _ ?_
      rw [← hL'] at hL
      exact (Subgroup.map_lt_map_iff_of_injective c.injective).1 hL)
  obtain ⟨g, hg⟩ := exists_transport (ρ' := ρ) (σ' := σ) c.symm a.symm b.symm
    (coordRep_symm_apply c a) (coordRep_symm_apply c b) g'
  refine ⟨g, fun H ↦ ?_⟩
  rw [hg, hg', Subgroup.map_map]
  congr 1
  convert Subgroup.map_id H
  ext x
  simp

end TopComb.UnitaryRep
